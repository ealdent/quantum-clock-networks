# Integration record · 1 January 2027

[Program](PROGRAM.md) · [Literature comparison](DISCOVERIES.md) · [Source census](studies/emergence-research/VERIFICATION.md)

The starting local and remote main were both `42bdc408`. All ten other live, in-scope linked checkouts and the primary checkout were clean. One additional registration had lost its Git link and contained no files. The active research/timeless-gowdy checkout and its branch were excluded. No branch, worktree, tag or release was removed or replaced.

The primary checkout moved from `emergence-research` to `main`. The linked checkouts on `codex/pr14-full-revision`, `codex/clock-flow`, `go_through_the_current`, `t3/quantum-clock-time-emergence`, `t3/catalog-lean-open-proofs`, `t3/review-emergence-research-advance`, `emergence-research-advance`, `release/direction-of-time`, `research/quantum-gravity` and `paper/signal-information` stayed on their own branches. No stashes were present.

## Branch decisions

These are the local tips before integration. The last two rows are remote-only. The historical paper branches remain available. For squash merges, identical root tree IDs at the cited commits establish file equality including binary distributions, even though the original commits may still appear in `git branch --no-merged`.

| Branch and tip | Decision |
| --- | --- |
| main · 42bdc408 | Starting point with the revised Paper V. Retain its newer manuscript, archives and prior-art assessment. |
| go_through_the_current · 1a0daf5d | Already in main via [PR 2](https://github.com/ealdent/quantum-clock-networks/pull/2). |
| codex/4-paper-references · 1c7abc8b, codex/5-related-work · 5cacd034, codex/6-proof-clarifications · 30119aa7, codex/7-lean-obstruction · 57290075, codex/8-rebuild-paper · ca1632ba | All five tips are ancestors through the Paper I stack, PRs 9–13. |
| release/direction-of-time · cfdbf3af, codex/pr14-full-revision and t3/pr14-lean-proof-review · d51e7c67 | Already in [PR 14](https://github.com/ealdent/quantum-clock-networks/pull/14) at a2348340. The remote release branch points to the later revision. |
| codex/resident-records · 2645d18e | Already an ancestor. The stale checkout has no additional working files. |
| t3/catalog-lean-open-proofs · 3476a4c2 | Identical to Paper IV at fb7a7663, tree 8675362e. No duplicate merge. |
| paper/signal-information · e57dd167 | Identical to Paper V at b658ca5f, tree 8a387625. Later corrections on main supersede this draft. |
| t3/review-emergence-research-advance · 874a9cc0, emergence-research-advance · 0bd16429, emergence-research · 74b0fa79 | Successive ancestors. Fast-forward to the last to retain the reviews, three areal-time drafts, studies and proof archives. |
| t3/quantum-clock-time-emergence · 46e8b4a4 | Merged at 2e0e2225. The [extended study](studies/time-gauge/README.md) subsequently moved into `studies/time-gauge/` with its Lean module names unchanged. |
| research/quantum-gravity · 96306bd0 | Merged at 41a9dab2. Retain the gravity subtree and unite both manifests. Common source files, requested counts and imports agree. Keep the later shared clock notes and log. [Gravity checkpoint](studies/time-gauge/gravity/CHECKPOINT.md) records its separate evidence. |
| codex/clock-flow · 496c6793 | Merged at 7e286931. All 1,247 study files and its verifier were retained. Reconcile the two uses of number 26 in the guides. |
| origin/paper-ii-ring-readout · 798f4baf | Same tree 03187c73 as [PR 3](https://github.com/ealdent/quantum-clock-networks/pull/3) at feb2ebdf. |
| origin/review/independent-verification · 8835d396 | [Historical AI review and test harness](https://github.com/ealdent/quantum-clock-networks/tree/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review) of c8f572b0, before the directory move. Kept at its original revision so the relative paths and verdict stay tied to the reviewed draft. |

## What the evidence counts

A working draft, a GitHub release and a peer-reviewed publication are different states. The [paper list](PROGRAM.md#manuscripts) distinguishes them. The original source material and earlier reports may use the branch names, problem numbering and novelty assessments current at the time.

- Run `python3 studies/emergence-research/verification/census.py` for locations and overlap in the nine tables. It checks the separate time-gauge manifest too. This is a source check. Read the [audit limits](studies/emergence-research/VERIFICATION.md), [areal-time proof guide](papers/areal-time/README.md#checking-the-draft) and [clock-flow verifier](studies/clock-flow/README.md#verification) before interpreting the counts.
- Run `python3 studies/time-gauge/verify.py --only manifest` for source files, imports, axiom requests and script coverage. Use `--only checks` to include the calculations, or omit that flag for the full Lean run. The combined manifest incorporates all 85 scripts, including the formerly separate radial sign check. The [saved log](studies/time-gauge/verification.txt) covers only the non-gravity branch's original 1,070 modules. Its 346 shared modules appear once in the union.
- The clock-flow calculations use `python3 -B tools/verify_clock_flow.py --only checks`. See [emergence verification](studies/emergence-research/VERIFICATION.md#numerical-checks) and [areal-time checks](papers/areal-time/README.md#checking-the-draft) for the separate synthetic tests.
- The [offline build](explainer/README.md#rebuild-and-check) checks distribution integrity, source mappings and the generated reader. The root manifest covers the tracked files except itself. It includes the later studies and [graph comparison](studies/frontiers/HOLEVO_PRIOR_ART.md).

## Checks during integration

These runs used the combined checkout on Apple silicon macOS, Python 3.12.16, NumPy 2.3.5, SciPy 1.17, SymPy 1.14 and mpmath 1.3. There are **527 distinct calculation paths** in the [index](explainer/program.html#inventory). Some programs run multiple examples. A passing calculation is evidence for its stated inputs.

| Suite | Result |
| --- | --- |
| `tools/verify.py --only checks` | 158 passed. 152 outputs matched exactly. Six had differences within the verifier's floating-point tolerances. Includes the two separate Paper III and IV calculations. |
| `tools/verify_frontiers.py --only checks` | 83 passed with their source and output records. Together with the other 156 above, these account for the reader's 239 programs. |
| [Paper V](papers/signal-information/verification/check_signal_information.py) | Output matched the [archived run](papers/signal-information/verification/logs/check_signal_information.txt) exactly, including the four rational checks. |
| `tools/verify_clock_flow.py --only checks` | 78 programs matched the saved results. |
| [Calculation archive](explainer/src/calculations.json) | 57 areal-time, 65 emergence and 85 time-gauge scripts passed twice. Their outputs matched after excluding run durations. The generated bandwidth plot matched byte for byte. [Reproduction script](tools/record_calculations.py) |
| [Two Paper V deductions](tools/check_consequences.py) and [wave signs](tools/check_wave_signs.py) | Additional checks outside the 527. Each inequality passed 560 random and 105 equality cases. The five sign rules passed exact comparisons at five spectral sums for 16 index choices each. |
| [Guide checks](explainer/README.md#rebuild-and-check) | The build reproduced both files. The program index contains 21,800 entries. Chrome 159 passed the original default reader tests and the offline program test at 1440, 390 and 320 pixels. We checked all 20 manuscript links, three tag destinations, saved searches, results, keyboard controls and return navigation. The eleven earlier companion copies in `processed/` have the same extracted text as the copies under `studies/`. |

The paper directories contain separate standalone checks and historical kernel reports. The source census, archive comparisons and calculation runs above do not amount to recompiling every Lean file.

### Targeted Lean compilation

A fresh temporary build used the imports in [the combined manifest](studies/time-gauge/verify.py) for eight targets and all of their local dependencies. All **824 modules** compiled under Lean 4.24.0 with `--trust=0 -DwarningAsError=true`. All **4,315 requested axiom reports** passed the verifier's counts, distinctness checks and allowlist of `propext`, `Classical.choice` and `Quot.sound`. The nine external dependencies matched Paper I's pinned revisions. Their compiled libraries were reused. This check covers the statements and their Lean dependencies, including both highlighted gravity examples. The comparison with published conventions is a separate written argument.

| Target files under `studies/time-gauge/` | Scope |
| --- | --- |
| [Monodromy](studies/time-gauge/gauge/Monodromy.lean) and [Emerge](studies/time-gauge/order/Emerge.lean) | Clock frames and order |
| [Orders](studies/time-gauge/late/Orders.lean) and [ElectricFields](studies/time-gauge/gravity/ElectricFields.lean) | Asymptotic coefficients and field identities |
| [Nearby](studies/time-gauge/polarized/Nearby.lean) and [Glide](studies/time-gauge/polarized/Glide.lean) | Word positivity and the Hilbert space construction |
| [SplitGravity](studies/time-gauge/gravity/SplitGravity.lean) and [SplitThreeWitness](studies/time-gauge/gravity/SplitThreeWitness.lean) | Constraint pair limits and divergent iteration |

The integration preserved every file from the three areal-time drafts, clock flow and the gravity subtree byte for byte. The clock and emergence study changes are limited to documentation, the census, the combined verifier and clarification of a calculation's source convention. All original Lean sources are unchanged.
