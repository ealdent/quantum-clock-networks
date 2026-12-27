# Authorship and AI contributions

This statement accompanies [*Exact Graph Optimization of Holevo Information and Counterexamples to Pairwise Fidelity Monotonicity*](release/signal-information.pdf#page=17). It describes the preparation of the working draft, formal Lean 4 proofs and verification code. Independent human confirmation of the account, verification of the work and acceptance of responsibility remain pending.

## Research direction

[Jason Adams](https://github.com/ealdent) initiated and directed the project by prompting the AI systems named below, asking questions and making suggestions. He did not derive any of the proofs.

## Scope of AI assistance

The project record attributes substantive research, formalization, verification, review and writing assistance to three AI systems, **OpenAI ChatGPT / Codex**, **Google Antigravity (Gemini)** and **Anthropic Claude**. No AI tool is an author. The exact division of work has not been independently reconstructed.

| Activity | Assistance provided |
| --- | --- |
| Mathematical research and derivations | OpenAI ChatGPT and Codex derived the initial graph convex optimization theorem, the mixed-state Golden–Thompson extension, the exact deficiency identity and equality rigidity classification, the semigroup domination bound, the negative-off-diagonal walk-series argument, the D1/D2 counterexamples and the four-state signed 4-cycle counterexample. Google Antigravity (Gemini) derived and formalized the exact 4-cycle Gibbs-manifold theorem (the strict entropy chain and global dual optimality for all `t ∈ (0, 1/2)`) and the elementary self-contained series-based compactness, continuity and KKT proof architecture used in Lean. |
| Formal verification (Lean 4.24.0) | OpenAI Codex wrote the original block-operator domination module (`Domination.lean`). Google Antigravity (Gemini) wrote the self-contained Lean 4.24.0 proof library (`VonNeumann.lean`, `JozsaSchlienzOpt.lean`, `JozsaSchlienzCounterexamples.lean`, `FannesCounterexample.lean`), integrated `Domination.lean`, wrote `Audit.lean`, built `inventory.tsv` and `theorems.tsv`, and assembled the standalone kernel-replay verifier (`verify.py`). |
| Numerical and symbolic checks | OpenAI Codex wrote the initial NumPy/SciPy primal–dual solver (`graph_solver.py`). Google Antigravity (Gemini) wrote the dependency-free Python standard-library verifier (`check_signal_information.py`) with exact rational checks, Jacobi eigensolver, active-set Newton primal–dual polish and random mixed-ensemble tests. |
| Related work and citation verification | OpenAI ChatGPT/Codex conducted the initial literature survey comparing prior results on Holevo bounds, fidelity matrices, semigroup domination and Gibbs manifolds. Google Antigravity (Gemini) verified publication metadata, DOIs, arXiv identifiers and theorem references against public bibliographic indexes. Anthropic Claude rechecked every DOI against Crossref and corrected the two for Berry–Sanders and Güneysu–Milatovic–Truc. |
| Review and correction | Anthropic Claude reviewed the draft against the Lean statements and the cited sources. It replaced the written argument for Step 2 in the proof of Theorem 2, which used an entropy inequality in the wrong direction, with a derivation from Theorem 1(a). The Lean proof of that step was already correct and is unchanged. |
| Subsequent revision | OpenAI Codex corrected the phase in Theorem 1(c) and the strictly feasible point in Theorem 2. It expanded the proof of Theorem 7, derived the exact-overlap criterion and rank example, clarified the prior literature, strengthened the Lean conclusions for Theorems 2 and 6, added exact polynomial checks, cross-checked the numerical examples with SciPy and SymPy, and rebuilt the distribution. |
| Writing, figures and distribution | Google Antigravity (Gemini) drafted the journal-format LaTeX manuscript, created the three-panel TikZ vector figure (`signal-figures.tex`), built the deterministic release archives (`release/`), wrote the distribution verifier (`check_release.py`) and recorded the verification logs. |

## What the checks establish

Lean checks proof terms under the encoded definitions, pinned Mathlib dependencies and three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and `verify.py` replays every compiled project constant directly through Lean's kernel via `Lean.Environment.replay`. The [standalone index](formal/theorems.tsv) describes the precise scope of each result. The [companion proofs](../../studies/frontiers/MIXED.md) cover finite mixed-state optimization by a basis measurement. The Golden–Thompson argument, infinite-dimensional limit, deficiency identity, equality classification, exact-overlap corollary and dimension example are written arguments.

The equal-prior three-state example appears in [CharlesArnal’s ATLAS Lean contribution](https://github.com/facebookresearch/atlas-lean/pull/50452). The paper verifies uniform optimality of both ensembles when the prior can vary.

Formal checking and AI-assisted review cannot substitute for independent human scrutiny, nor can they certify historical priority or physical adequacy. Any human author taking responsibility for this work must inspect the definitions and proofs, verify all citations and attribution, and correct any errors.
