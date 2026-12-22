# Authorship and AI contributions

This statement accompanies [*How Long Can a Quantum Clock Hide the Direction of Time?*](release/direction-window.pdf#page=19). It describes the preparation of the working draft and the associated code. Human confirmation of the account, verification of the work and acceptance of responsibility are pending.

## Research direction

[Jason Adams](https://github.com/ealdent) initiated and directed the quantum clock project. He framed the question of what an observer can learn about time from stationary systems, supplied earlier research material, and prioritized the full classification of clocks with maximal delay and the sharp signal bound. He directed the comparison with prior work, formal verification and preparation of a reproducible manuscript.

## Scope of AI assistance

OpenAI ChatGPT and Codex contributed substantively to this work. The Codex environment used for preparation identified its model family as GPT-6. A complete version history for earlier assistance is unavailable. No AI tool is an author.

| Activity | Assistance provided |
| --- | --- |
| Questions and mathematical research | Formulated decision problems, proposed conjectures, explored proof strategies, identified counterexamples, derived results, treated limiting and degenerate cases, and constructed proofs. The work included the Gram phase argument, extremal normal form, sharp scores and the role of additional inputs. |
| Interpretation | Distinguished the sign of a specified step from the origin of temporal order, and the number of dates spanned from the number of inputs measured. Examined the stationary construction and continuous sampling assumptions. |
| Formal verification | Codex wrote and revised Lean definitions, proofs and auxiliary lemmas, resolved elaboration errors, assembled the dependency closure, linked statements to the manuscript and wrote the axiom checks. |
| Numerical work | Designed, implemented, ran and interpreted finite matrix and permutation calculations, including separate evaluations of the six-level example and a comparison of generators with identical integer samples. |
| Related work | Searched scientific literature and citation records, inspected primary texts, compared hypotheses and revised the scope of the contribution in light of earlier algebra-chain, gate and cycle constructions. |
| Writing, figures and distribution | Drafted and edited the manuscript, proofs, bibliography, disclosure and explanatory materials. Codex produced the TikZ figure, assembled the archives and ran the build, rendering and consistency checks. |

## What the checks establish

The paper gives a short route to the window bound using chains of algebras. The Lean proof propagates Gram phases. For the numerical examples, a calculation indexed by permutations is compared with a projection of the difference of density operators in the physical tensor product. Both calculations share modelling assumptions. The [verification record](verification/) distinguishes these checks from exact statements.

Lean checks proof terms under the encoded definitions, dependencies and axioms. It cannot decide whether the definitions capture an apparatus, whether all prose matches the formal statements, or whether prior work already contains a result. AI review and agreement among automated checks cannot substitute for independent human scrutiny. Any human author taking responsibility for this work must understand and defend the arguments, check the references and attribution, and correct any errors.
