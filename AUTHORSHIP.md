# Authorship and AI contributions

**Jason Adams** ([@ealdent](https://github.com/ealdent)) is the human author and project lead. He posed the research questions about relational clocks, directed the investigation of simultaneous network synchronization and its limits, requested the search for equivalent results in other fields, and directed the preparation of a public draft for verification.

**OpenAI's ChatGPT** contributed to the mathematical substance of this work. It proposed and developed the proof arguments, including the cycle obstruction, its two-pair strengthening and the balanced-triangle estimate. It searched the literature, drafted the manuscript, wrote the numerical checks and partial Lean formalizations, and assembled the repository. The AI system is a tool and is not listed as a coauthor.

## Verification status

**Anthropic's Claude** reviewed the [original draft](https://github.com/ealdent/quantum-clock-networks/tree/c8f572b0644eb855971156a6409e100b4a65a2cd) and produced a [report, test programs and logs](https://github.com/ealdent/quantum-clock-networks/tree/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review). Its review informed the revised checks for Sections 5, 7 and 11, the clarification in Section 4 and the numerical comparison in Section 14. ChatGPT implemented the revisions. The comparison is attributed to that review and uses floating-point calculations.

The manuscript combines the network proof and the subsequent two-pair argument from research drafts dated 16 December 2026. The combined text was typeset and the Python checks were run during preparation. The included Lean log is an extract from an earlier run. The scope of the formal results is documented in [formal/README.md](formal/README.md).

The work is being shared for scrutiny. Human verification of the complete argument is pending. The numerical checks and partial formalizations cannot establish the full theorem on their own. The literature search may have missed earlier equivalent results. No claim of priority, independent validation or peer review is made.
