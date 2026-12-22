# Readiness for Quantum

**Local review draft only.** No arXiv posting, journal submission, outreach, code release or licence grant has been made for this work. The [manuscript](direction-window.pdf), [source](direction-source.zip) and [Lean project](direction-lean.zip) are available for inspection. See the [verification record](VERIFICATION.md) for the tested files and limitations. The principal outstanding work is human scientific review and a genuine decision on authorship and responsibility.

## Editorial case

The reader can infer a sign from the correlations of ordered, stationary preparations. In the most delayed clocks a single complex product both detects the sign and, together with one return magnitude, determines the clock up to equivalence. This connects the classification to an attainable probability, an equality case and a physical readout. A useful six-level test takes eleven consecutive dates but uses only three quantum inputs. Adding a fourth distinct date cannot improve it. Repeating one of the three can.

The [editorial policy](https://quantum-journal.org/editorial-policies/) sets a high bar for technical or conceptual significance. This paper is a plausible specialist contribution. The case rests principally on the operational classification and sharp signal law, followed by the distinction between repeated and distinct inputs and the stationary realization. Its importance and originality still need assessment.

| Issue to check | Why it matters |
| --- | --- |
| [Algebra chains](../../explainer/index.html#literature/39) | [Jaques and Rahaman](https://arxiv.org/abs/1710.00427), Lemma 3.5 and Theorem 3.6, give a short route to the cutoff. The application to orbit alignment is a deduction. |
| [Sharp construction](../../explainer/index.html#literature/40) | [Pullagurla](https://doi.org/10.5281/zenodo.24914421), Theorem 3 and section 3.3, gives a closely related real gate. A phase modification suffices for the sign problem. The preprint's own proof files have not been audited here. |
| [Invariant length and small measurements](../../explainer/index.html#literature/42) | [Wang and Guo](https://arxiv.org/abs/2612.22054) give a sharp word-length result and cycle example. Distinguish the length of the product, number of supplied copies and span of dates. Invariant tests and averaging have extensive precedent. |
| [Related identifiability results](../../explainer/index.html#literature/41) | Check calibration, pure-state tomography, projective equivalence, unitary normal forms and the [continuous-time comparison](../../explainer/index.html#literature/43). An equivalent theorem may use other terminology. |

The paper makes no claim of exclusive priority. Recheck the bibliography and recent work before deciding whether the contribution clears the journal's threshold.

## Scientific sign-off still needed

- [ ] A human author should rederive the decision criterion and the window bound with the quantifiers in the paper. Check especially the adverse common frame, finite selections including repetitions, and extension off a proper cyclic subspace.
- [ ] Independently check the normal form, phase equivalence, two invariants and both equality classes, including dimension two. Verify the sign convention for the cyclic permutation and the factor of two in the success probabilities.
- [ ] Check the small-port calculations and their relationship to the formal proofs. In particular, review the lifting argument for (11), the duplicate and four-distinct converses, the five-date lower bound, the perturbation argument and the two logarithms. Confirm that none is presented as an optimum for all inputs in the window.
- [ ] Check the stationary construction, fixed marginals before scrambling, energy degeneracy, unknown origin, the continuous-delay assumptions and the supplied order of labels. A sign decision does not explain where the ordering comes from.
- [ ] Read the [statement map](lean/theorems.tsv) against the definitions and theorem statements. Reproduce the [independent numerical calculation](../formal/check_clock_delay.py). Resolve any differences before updating the manuscript, evidence and disclosure together.
- [ ] Obtain independent expert scrutiny of the mathematics, physical interpretation and literature comparisons before relying on the results. No independent human assessment has been recorded. This is a recommended scientific precaution.

## Authorship and rights

- [ ] Confirm the human author's substantial intellectual contribution and the full author list. Verify the byline, contact details, any applicable affiliations, funding, acknowledgments, competing interests and prior dissemination. Do not infer these from a repository identity.
- [ ] Revise the [detailed AI account](AI-USE.md) and page 19 to reflect the human work actually done. Check every statement, proof, figure and reference. Each author must understand, defend and accept responsibility for the complete work. Keep the draft status until these facts are true.
- [ ] Check originality, prior-publication and concurrent-review conditions and the rights to every component under the [journal terms](https://quantum-journal.org/about/terms-and-conditions/). Decide how to license the paper and, separately, the code. The [current package notice](lean/NOTICE.md) permits no public release. Review third-party terms and any exceptions to CC BY before sharing any material.

## What would document priority?

A public version records which arguments were available by that date. It cannot rule out an earlier result or prevent independent work. For this project a useful first version would state and prove the classification and sharp signal law, including their hypotheses and the relationship to earlier work. A title, announcement or private commit leaves others without the argument to assess.

After human approval, the simplest route for this paper is the **quant-ph preprint with matching proof sources**. For a TeX submission, [arXiv supports ancillary program code](https://info.arxiv.org/help/ancillary_files.html) under `anc/` and retains it with that particular article version. Include the essential reasoning in the manuscript itself. Confirm licensing, file layout, download and reproducibility before relying on this option. The current two local ZIPs are separate review materials.

GitHub distribution would be optional. The [public tree checked on 22 December 2026](https://github.com/ealdent/quantum-clock-networks/tree/caf9423631bc9bf99950e2864a0ce2bc5c2e32df) contains earlier papers I and II. The local research branch has private inputs under `processed/` and a reader embedding other drafts. **Do not use this branch as the public release tree.** A future release could add only reviewed material to the current public history, preserving independent updates there. [GitHub includes the tagged source tree](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases) even when only selected files are attached.

If used, [enable immutability before publishing](https://docs.github.com/en/code-security/how-tos/secure-your-supply-chain/establish-provenance-and-integrity/prevent-release-changes). Put the exact files, theorem map, version and checksums in the assets. [GitHub locks the tag and assets](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases) and generates an attestation. Notes remain editable and the release can be deleted. An optional [versioned Zenodo record](https://help.zenodo.org/docs/deposit/manage-versions/) for the reviewed proof package would give it a separately citable identifier.

## Venue steps for a future decision

Guidance checked on 20 December 2026. Recheck at the time of any future decision. These notes authorize no external action.

1. The [author instructions](https://quantum-journal.org/instructions/authors/) call for assumptions and main results on the opening pages and require a contribution statement covering AI use. See pages 1–2 and 19. The journal class is optional and the journal sets no fixed length or cover-letter requirement. The current source uses the standard article class.
2. arXiv has its own [moderation and AI policy](https://info.arxiv.org/help/moderation/index.html) and [endorsement rules](https://info.arxiv.org/help/endorsement.html) for first submissions and new categories. Check eligibility and the [TeX requirements](https://info.arxiv.org/help/submit_tex.html) when preparing a final version. A local build cannot test arXiv's processing or moderation. Every posted version is permanent and its [licence](https://info.arxiv.org/help/license/index.html) is irrevocable.
3. *Quantum* requires a public arXiv version in or cross-listed to **quant-ph**, and a choice of one to three topical groups. None has been filed. Confirm the current categories, the correct arXiv version, and any supplementary material. The journal encourages open code and may require free anonymous access for evaluation. Any future distribution of this project needs an appropriate rights decision first. See the [submission and code policies](https://quantum-journal.org/instructions/authors/).
4. There is no submission fee. The [publication fee page](https://quantum-journal.org/payment/) lists €600 regular, €100 reduced and a full waiver for those who need it. No selection or financial commitment has been made.
5. If accepted, the final manuscript must be on arXiv under CC BY 4.0 and include clickable DOI links for references with DOIs under the [journal terms](https://quantum-journal.org/about/terms-and-conditions/). Recheck preprints for later publication, final pagination, equation references and changed identifiers. Rebuild and inspect the exact final version before considering any upload.
