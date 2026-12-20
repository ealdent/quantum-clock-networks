# Human contributions and use of AI

This account accompanies [page 19 of the private draft](direction-window.pdf#page=19). It describes the preparation of *How Long Can a Quantum Clock Hide the Direction of Time?* and the related verification materials. It has not been approved as an author's declaration. The [project record](../../AUTHORSHIP.md) covers the other manuscripts separately.

## What the human directed

Jason Adams initiated the quantum clock project and set the question of what a stationary system could tell an internal observer about time. He supplied earlier research material, asked for the claims to be reconciled and tested, and set priorities as the results developed. For this paper he singled out the classification of **all** clocks with maximal delay and the sharp signal bound. He asked for formal verification, an assessment against the literature, a searchable explanation, and preparation for possible submission to *Quantum*. He directed that work remain local.

These are the contributions documented so far. A name on this draft does not establish that the named person has reconstructed the proofs, selected the final claims or approved the work. No specific unaided derivation, complete reference check, independent human review or acceptance of responsibility is attributed here. The [review checklist](READINESS.md) records the decisions that remain with the human author.

## How the tools were used

OpenAI ChatGPT contributed to the research conversations and prior material. OpenAI Codex worked in the repository and in related research discussions. The current coding environment identifies Codex as based on GPT-6. This identifies the environment for this preparation only. Exact build identifiers and a reliable model history for the earlier conversations are unavailable. A separate scientific contribution cannot be reliably assigned to a particular model version.

| Part of the work | Scope of AI assistance |
| --- | --- |
| Questions and conjectures | Proposed ways to turn a broad question about time into decision problems. Helped specify the sign experiment with labelled copies and a common unknown basis. Explored which resources change observability. |
| Mathematical research | Proposed proof strategies, tested conjectures, found counterexamples, worked through special and degenerate cases and derived arguments. These include Gram phase propagation, the last possible delay, the weighted shift and its residual direction, the extremal signal and the effect of adding or repeating ports. |
| Interpretation | Distinguished sign information from temporal ordering and the operational cutoff from the length of an invariant. Identified the assumptions needed for a stationary realization and what changes when real delays can be chosen. |
| Formalization | Codex authored and revised Lean definitions, proof scripts and auxiliary results, fixed elaboration errors, checked dependencies and assembled the focused verification project, statement index and axiom audit. |
| Computation | Designed, wrote, ran and interpreted finite matrix and permutation checks. Compared analytic formulas with independent implementations, including the real predecessor and its phase modification, the six-level scores, and different generators with identical samples. |
| Literature | Used searches, citation records and primary texts to find related work, compare hypotheses and derive connections. Revised the proposed contribution in light of the algebra-chain bound, its sharp example and prior cycle tests. Prepared citations, checked metadata and wrote the [related-work notes](../formal/RELATED_WORK.md). |
| Writing and illustration | Codex drafted and edited the scientific text, proofs, appendices, bibliography and disclosures. It designed and wrote the [vector figure](clock-window.tex) in TikZ using the six-dimensional example. It also produced the [interactive explanation](../../explainer/index.html#direction), mathematical displays, controls and tests. |
| Reproducibility | Prepared the source and proof archives, instructions and checksums. Ran build, rendering, numerical, browser and proof checks and inspected results. Updated the draft as inconsistencies were found. |

## What was checked and by whom

The AI-assisted process compared more than one mathematical route. For example, the paper explains the short deduction from a published bound on chains of algebras. Lean uses an argument about the phases of successive Gram entries. For the small-input scores, one calculation diagonalizes a matrix indexed by permutations. A second numerical route projects the difference of density operators onto the invariant subspace in the physical tensor product. Both computations use Schur–Weyl duality. The Lean proofs of the three- and four-port optima use invariant operators and bounds on the corresponding moments. These routes can expose errors in each other. They share the same model and were developed or evaluated with AI assistance. Agreement among them is not independent human replication.

Lean's kernel checks proof terms for the definitions and hypotheses given to it. The package records axiom dependencies and compares named statements with the project sources. This does not decide whether the definitions model a proposed apparatus, whether the prose has all required qualifications, or whether another paper already proves a result. The numerical and browser tests cover finite inputs. Primary-source checks by AI can still miss a premise, an earlier paper or a bibliographic error.

No AI tool is an author. Any human submitting this work must have made a substantial contribution, check and be able to defend the complete paper, correct errors, confirm rights, and take responsibility for the claims and how they are presented. The record of human work and the disclosure must be brought up to date after that review. This account omits private communications and identifying operational details.

See the [journal's contribution guidance](https://quantum-journal.org/instructions/authors/), [terms](https://quantum-journal.org/about/terms-and-conditions/) and [arXiv's policy on generative language tools](https://info.arxiv.org/help/moderation/index.html).
