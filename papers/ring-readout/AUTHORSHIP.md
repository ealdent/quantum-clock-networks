# Authorship and AI contributions for Paper II

**Jason Adams** ([@ealdent](https://github.com/ealdent)) is the human author and project lead. He posed the questions about relational clocks and distributed quantum sensing, directed the investigation of resource costs and earlier equivalent results, and requested a public working draft for verification.

**OpenAI’s ChatGPT** contributed to the mathematical substance of this paper. It developed the auxiliary-pair bounds, vertex-cover criterion, quantitative deficit argument, pure-link entropy estimate and coding connection. It searched for related work, drafted the manuscript, wrote the Python programs and partial Lean formalization, and ran the checks. The AI system is a tool and is not listed as a coauthor.

**Anthropic’s Claude** [reviewed the draft at `9b8a19b`](https://github.com/ealdent/quantum-clock-networks/pull/3#issuecomment-7826899762). It identified two citation issues, requested detail on general measurement outcomes and reported a stronger numerical bound for a five-vector optimization in Theorem 3. ChatGPT checked the citations, supplied a finite convexity argument for general outcomes, derived the analytic bound and matching five-vector example, and strengthened the counting argument that combines the edge deficits. The example establishes sharpness only for the relaxed optimization.

Claude’s [follow-up](https://github.com/ealdent/quantum-clock-networks/pull/3#issuecomment-7827871716) supplied the alternative measurement and the Schmidt rank comparison in Appendix A. ChatGPT recast the construction in terms of the signal subspace and added numerical checks. The review concerned the earlier draft. The new arguments have not undergone independent human review.

## Status

The paper extends the distributed measurement formulation of [Paper I](../cycle-obstruction/). The [previous review](https://github.com/ealdent/quantum-clock-networks/pull/2) concerned Paper I alone. The present manuscript and its proof claims still require independent human review.

[The verification notes](README.md#reproduce-the-checks) and [Lean scope](formal/README.md) distinguish the checks from the arguments that remain on paper. The literature comparison may have missed earlier results. This draft makes no claim of priority, peer review or experimental validation.
