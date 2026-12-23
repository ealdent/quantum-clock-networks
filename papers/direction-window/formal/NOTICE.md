# Provenance and attribution

These Lean sources accompany *How Long Can a Quantum Clock Hide the Direction of Time?* by Jason Adams. They contain the definitions and proofs needed to check the results listed in [theorems.tsv](theorems.tsv).

## Licences

The original Lean proofs, definitions, audit, Python verifier, build configuration and machine-readable proof inventories are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The original explanatory text, including the README, is licensed under [Creative Commons Attribution 4.0 International](CC-BY-4.0.txt) (`CC-BY-4.0`), as are the accompanying manuscript and figure.

These grants apply to the rights held by the contributors. Third-party materials retain their own terms. Please retain applicable notices when redistributing the software. For attribution, use Jason Adams, the title above and the [project URL](https://github.com/ealdent/quantum-clock-networks). The [citation metadata](CITATION.cff) and [BibTeX entries](CITATION.bib) identify the manuscript and the software separately.

## Provenance

OpenAI ChatGPT and Codex contributed to the mathematical research, computations, interpretation and writing. Codex wrote and revised Lean code, assembled this distribution and ran the automated checks. Anthropic’s Claude reviewed the manuscript and proofs, drafted [Conservation.lean](Direction/Conservation.lean) and [Corollaries.lean](Direction/Corollaries.lean), and contributed the explicit kernel replay in [verify.py](verify.py). Codex integrated those contributions, added [Scope.lean](Direction/Scope.lean) and checked the revised package. The manuscript describes the human direction of the research and the scope of AI assistance. Independent human review is pending.

The real channel example in [Direction/Precedent.lean](Direction/Precedent.lean) uses the construction of [Pullagurla, Theorem 3 and Section 3.3](https://doi.org/10.5281/zenodo.24914421). This project proves the matrix comparison and the effect of the phase change. It does not import or audit the preprint's verification files.

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/tree/v4.24.0), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). These are obtained separately and retain their respective licences and third-party notices.
