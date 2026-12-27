# Provenance and attribution

These Lean sources accompany *Exact Program-Dimension Scaling for Universal Programmable Quantum Measurements* by Jason Adams. They contain the complete, self-contained definitions and proofs needed to verify every result indexed in [theorems.tsv](theorems.tsv).

## Licences

The original Lean proofs, definitions, audit, Python verifier, build configuration and machine-readable proof inventories are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The original explanatory text, including the README, is licensed under [Creative Commons Attribution 4.0 International](CC-BY-4.0.txt) (`CC-BY-4.0`), as are the accompanying manuscript and TikZ figure.

These grants apply to the rights held by the contributors. Third-party materials retain their own terms. Please retain applicable notices when redistributing the software. For attribution, use Jason Adams, the title above and the [project URL](https://github.com/ealdent/quantum-clock-networks). The [citation metadata](CITATION.cff) and [BibTeX entries](CITATION.bib) identify the manuscript and the software separately.

## Provenance

Jason Adams initiated and directed the project, prioritized formalization of the programmable-measurement bounds, and directed verification and release preparation. OpenAI ChatGPT and Codex developed the initial mathematical deduction (`studies/frontiers/PROGRAMMING.md`) and literature comparison (`studies/formal/RELATED_WORK.md`). Google Gemini (Antigravity) wrote the complete self-contained Lean 4.24.0 formalization (`ProgMeas/*`), including the explicit Cayley-chart adaptive zoom-in decoder, zero-series Sylvester Taylor upper bound, binary POVM spectral convexification, full transitive axiom audit, and `Lean.Environment.replay` kernel replay verifier. Anthropic Claude (Fable 5.2) reviewed the package and added the classical-program definitions and statements (`IsClassicalState`, `universal_classical_upper_bound`, `binary_povm_classical_upper_bound`, `projective_scaling_classical`, `binary_povm_scaling_classical`). OpenAI Codex subsequently revised the manuscript, numerical checks, theorem index and explanatory comments. AI tools are not authors, and independent human review remains pending.

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/tree/v4.24.0), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). These are obtained separately and retain their respective licences and third-party notices.
