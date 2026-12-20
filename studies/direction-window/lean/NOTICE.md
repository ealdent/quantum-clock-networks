# Provenance and use

This is a local review copy for *How Long Can a Quantum Clock Hide the Direction of Time?* in Jason Adams’s quantum-clock-networks research project. It carries no grant of a public redistribution or software licence. Rights, authorship and a suitable future licence require human confirmation before release. No licence is selected on anyone's behalf.

The Lean sources are a focused extraction from the project's own mathematical developments. OpenAI ChatGPT and Codex provided substantive research, mathematical, programming and writing assistance. Codex wrote these extensions, selected the proof dependencies and assembled the verifier. A machine check does not constitute independent human review. See the manuscript's contribution statement for the scope of AI use. Neither tool is an author.

The project reuses standard Lean and Mathlib APIs. The audit uses the Lean environment and axiom collector in the same way as the parent project's checker. The archive references external packages by their upstream repositories and pinned revisions. It contains no external dependency source, binaries, downloaded papers, Git history or user data. The original projects retain their respective terms.

- [Lean 4.24.0](https://github.com/leanprover/lean4/tree/v4.24.0) includes its own licensing and third-party notices.
- [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and each transitive package carry their own licences. See `lake-manifest.json` for the complete dependency list.
- The real channel example in `Direction/Precedent.lean` is based on the mathematical construction in [Pullagurla, Theorem 3 and Section 3.3](https://doi.org/10.5281/zenodo.24914421). The matrix comparison and phase calculation were proved in this project. The package neither imports nor audits the preprint's verification files.
