# Observers in a stationary universe

This is the reproduction archive for Internal_Interventions.pdf. The note is a private research draft. ChatGPT developed the candidate arguments, formalizations and tests in response to Jason's research question. No claim of priority, external peer review or experimental confirmation is made.

## Start here

- Pages 3–6 explain why a state alone can give the wrong counterfactual, and how a Hamiltonian can certify independent controls.
- Pages 7–11 give the positive loop expansion and its failure outside the stated family.
- Pages 12–21 treat reversible clock configurations, a transmission threshold, a variational gap bound and robustness.
- Pages 22–27 identify candidate controls from excitation energies and give the internal controller's effective field. The comparison with a literal clamp is separate.
- Pages 28–29 discuss prior work and define the scope of the proofs.

## Run the checks

Use Python 3.12, Lean 4.24.0 and the packages in requirements.txt. No mathlib or Lake downloads are used. With Lean on PATH, run from the extracted directory.

```sh
python check.py --only lean
python check.py --only python
python check.py --save reproduced.json
```

The first two commands run separate suites. The third runs both. You may point the LEAN environment variable to the absolute path of the executable. If using elan, the lean-toolchain file specifies the version. Python tests require assertions to be enabled. The sparse spectrum calculation can take about a minute and require roughly a gigabyte. Use --skip-spectrum to omit only that numerical step. Last digits of eigenvalues, eigenvector signs and other floating point results may vary. checks.json records the complete run, the dependency list for each explicit Lean theorem and source hashes. The program constructs temporary modules and verifies the cross-file imports there.

## Scope of each check

| File | Content |
| --- | --- |
| Locality.lean | Partial masks, per-term support, joint closure and binary average energy. |
| Calibration.lean | Mass factorization from readiness and pins, invariant ratios, approximate two-sided inequalities. |
| Certification.lean | Joint product and forced-ray conclusion given uniqueness. Imports Locality and Calibration. |
| Coherence.lean | Phase witness, mask coefficient recursion and rigidity from the alignment equations. |
| Disjunction.lean | Fixed points of OR networks with arbitrary resets and the residual cycle criterion. |
| Expansion.lean | Full finite product expansion and exact normalization criterion for a fixed incidence matrix. |
| Noise.lean | Weighted excess, hidden scenario mixtures, independent noise, ring sharpness. |
| Traces.lean | Equivalence of schedules for commuting actions, separating reversible probes, endpoint count. |
| Heights.lean | Finite-support acyclic orientations and local height representation. |
| Sections.lean | Parallel extensions, clashes on merging paths and metric error bounds. |
| Instruments.lean | Unnormalized expectation transformers, supported reweighting and permissible interchange. |
| Relay.lean | Exact endpoint dependence for one-use swaps. |
| LocalSpectrum.lean | Low-degree local subset tests imply global equality, also coordinate by coordinate. |
| Flip.lean | Abstract commuting involutions, orbit coordinates and toggling. |
| Field.lean | Two-dimensional field block and response algebra. |
| Autonomous.lean | Transverse controller block, calibration, gap and nonzero mismatch. |

Lean checks individual implications using their stated hypotheses. The quantum Hilbert-space realizations, model-to-axiom correspondences, asymptotics, energy inequalities and physical interpretations require the paper's analytic arguments. The 263 declarations are not 263 separate research discoveries.

| Program | Method |
| --- | --- |
| stationary.py | Diagonalize a positive local Hamiltonian on three-policy systems with hidden direction. Check the effect and the calibration failure. |
| cycles.py | Integer sums on 4,165 directed graphs. Check the expansion, minimal sets, bounds and reachability with all other sites relaying. |
| graphs.py | Independent orientation, height and three-state probe enumeration up to five vertices. |
| quantum.py | Diagonalization on the legal two-site clock space, basis discovery, forced solutions, perturbations and false positives. |
| pathcheck.py | Exact path partition sums and trial energies. Sparse diagonalization is confined to the legal propagation block. |
| fields.py | Basis-blind local axis search, finite fields, joint penalties and trace distances on five qubits. |
| autonomous.py | Four signs on two controlled spins, across five transverse strengths. |

## Rebuild the note

The vector figures are included. To regenerate them, run python figures.py. A standard TeX Live installation with pdfLaTeX and the packages imported in the source can then rebuild the note.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Internal_Interventions.tex
pdflatex -interaction=nonstopmode -halt-on-error Internal_Interventions.tex
```

Use sha256sum -c SHA256SUMS to check the distributed files before regeneration. Rebuilt PDFs can differ in metadata and fonts.
