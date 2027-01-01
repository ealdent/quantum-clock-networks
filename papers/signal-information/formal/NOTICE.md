# Provenance and attribution

Version 0.2.0 of this Lean package accompanies *Sharp Bounds for Holevo Information, Root Fidelity and Block Dephasing* by Jason Adams. They contain the definitions and proofs needed to check the results listed in [theorems.tsv](theorems.tsv).

## Licences

The original Lean proofs, definitions, audit, Python verifier, build configuration and machine-readable proof inventories are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The original explanatory text, including the README, is licensed under [Creative Commons Attribution 4.0 International](CC-BY-4.0.txt) (`CC-BY-4.0`), as are the accompanying manuscript and figure.

These grants apply to the rights held by the contributors. Third-party materials retain their own terms. Please retain applicable notices when redistributing the software. For attribution, use Jason Adams, the title above and the [project URL](https://github.com/ealdent/quantum-clock-networks). The [citation metadata](CITATION.cff) and [BibTeX entries](CITATION.bib) identify the manuscript and the software separately.

## Provenance

Jason Adams initiated and directed the project by prompting the AI systems named below, asking questions and making suggestions. He did not derive any of the proofs.

OpenAI ChatGPT and Codex derived the initial graph-optimization argument, mixed-state Golden–Thompson extension, semigroup domination bound, negative-off-diagonal series argument, D1 and D2 examples, four-state signed 4-cycle counterexample, original [Domination.lean](SignalInfo/Domination.lean) module, numerical primal–dual solver and literature survey. Google Antigravity (Gemini) formalized the self-contained Lean 4 proof library ([VonNeumann.lean](SignalInfo/VonNeumann.lean), [JozsaSchlienzOpt.lean](SignalInfo/JozsaSchlienzOpt.lean), [JozsaSchlienzCounterexamples.lean](SignalInfo/JozsaSchlienzCounterexamples.lean) and [FannesCounterexample.lean](SignalInfo/FannesCounterexample.lean), including the exact 4-cycle Gibbs-manifold theorem), assembled the standalone package with kernel replay in [verify.py](verify.py), wrote the independent verification script, drew the TikZ figure and drafted the journal-format manuscript.

Anthropic Claude reviewed the manuscript, corrected the written argument for strict positivity of the optimizer and repaired two DOI links. OpenAI Codex subsequently corrected the trace phase and strict-feasibility construction in the manuscript, expanded the equality argument, strengthened the public Lean statements of Theorems 2 and 6 to expose the witnesses already constructed in the proofs, and updated the checks and distribution. Codex formalized the six implications in Appendix A, the singular block representation with rectangular factors, the operator extension, both finite equality arguments and the graph, dimension and example results. It integrated all three companion collections into this archive and extended the verifier and proof index. It also exposed the complex trace series, strict feasibility and scalar equality as separate results. Codex also derived the weighted inverse problem and both sharp bounds, wrote and formalized the polar proofs by exponential and variance estimates, derived and formalized the convex separation argument from the graph trace bound, and extended the dependency checks. These contributions are reported from the project record and await human confirmation.

The equal-prior example with three overlap magnitudes increasing from `1/2` to `5/8` appears in [CharlesArnal’s ATLAS Lean contribution](https://github.com/facebookresearch/atlas-lean/pull/50452), closed without merge. This package proves the uniform prior is optimal for each alphabet over all priors. It imports no ATLAS code. No priority claim is made.

The project uses [Lean 4.24.0](https://github.com/leanprover/lean4/tree/v4.24.0), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). These are obtained separately and retain their respective licences and third-party notices. Independent human review is pending.
