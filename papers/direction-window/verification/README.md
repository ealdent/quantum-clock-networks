# Verification record

These automated checks cover the [working draft](../release/direction-window.pdf), [source archive](../release/direction-source.zip) and [Lean archive](../release/direction-lean.zip) identified by the [asset checksums](../release/SHA256SUMS). The checks were run on 22 December 2026. Human verification is pending.

The [archive checker](check_release.py), [Lean verifier](../formal/verify.py) and [numerical experiments](check_clock_delay.py) use [Apache 2.0](../formal/LICENSE). This guide uses [CC BY 4.0](../paper/CC-BY-4.0.txt).

## Rebuild the formal results

From a fresh extraction of the proof archive run the following with Python 3.10+, Git, Lean 4.24.0 and Lake.

```sh
cd direction-lean
python3 verify.py --cache --fresh
```

The recorded test used Python 3.15.3, a separate Lean 4.24.0 installation, an isolated home directory and no inherited Lean or Lake search paths. It started outside the repository with no compiled project objects. The nine pinned upstream checkouts were already available with the public Mathlib cache unpacked in them, so this run omitted `--cache`. Their revisions matched the [manifest](../formal/lake-manifest.json), including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. No symbolic link in the supplied dependency tree pointed outside the extracted project. A new installation needs network access for those dependencies.

| Check | Outcome |
| --- | --- |
| Source checksums before and after compilation | 46 files matched. All 47 extracted files, including the manifest, still matched the ZIP. |
| Build with warnings as errors | 33 local modules compiled. |
| [Transitive axiom audit](../formal/Audit.lean) of the compiled modules | 2,592 local constants checked. No local axioms or forbidden dependencies were reported. |
| Kernel replay of the compiled project modules | Lean's kernel accepted every local constant again. The imported libraries were loaded as built. |
| [Theorem inventory](../formal/inventory.tsv) | 1,126 names matched their source locations, printed signature hashes and axiom sets. |
| [Paper index](../formal/theorems.tsv) | Each of 145 explicit `#print axioms` queries reported exactly `propext`, `Classical.choice` and `Quot.sound`. |

The [Lean report](logs/lean.txt) retains the verification summaries and all individual axiom queries. It omits routine cache and compilation progress. Separate test copies with a changed Lean source, an unexpected Lean file or a pre-existing project object were rejected. Lean's kernel checks each declaration when the build compiles its module. The audit reads the compiled modules and does not check their proofs again. In Lean 4.24.0 the `--trust=0` option passed to the audit does not re-check imported modules. The replay step therefore re-checks every constant of the project modules with the kernel. The imported libraries are loaded as built and are not replayed. In a separate test copy, a deliberately invalid declaration was added to the root module with kernel checking disabled for that declaration. The build and an axiom audit restricted to that module accepted the change. The verifier’s replay rejected it with a kernel type mismatch.

The kernel checks proof terms under the definitions and assumptions in the package. The alternative algebra-chain argument, the general trace formula, the analytic perturbation argument and the logarithm example are separate paper arguments or calculations. The same applies to the value formula for a general list with its Haar averaging and translation arguments, the commutant computation for the real predecessor, and the remarks on triangle tests, the Fine–Wilf threshold and Haar means. See page 19 and the [proof guide](../formal/README.md) for the scope and trust assumptions.

## Numerical checks

[check_clock_delay.py](check_clock_delay.py) ran with Python 3.12.16 and NumPy 2.3.5. The [output](logs/check_clock_delay.txt) covers the real gate and phase modification in dimensions 2–48, and sampled clocks in dimensions 2–8. It compares a permutation calculation with trace norms on the logical tensor product for ten schedules, before any stationary encoding.

For the optimal six-level example the best triple among dates 0 to 10, namely 0, 5 and 10, scores 0.5608924112. A fourth input repeating one of those dates raises this to 0.5745776683. On the five distinct dates 0, 5, 10, 1 and 6, the paper's explicit detector achieves 0.5625838671. The value 0.5667659649 is a **numerical** optimum for that fixed schedule. The five-date proof establishes a strict improvement over triples from dates 0 to 10 without claiming an optimal detector.

The same six-level clock scores **0.5827514057** on dates 0, 10 and 20. This triple lies outside the first window. The script uses the return recurrence (7) in rational arithmetic to check the signed imaginary products 27/256 and −38474757/268435456, then compares them with direct matrix powers and permutation-based optimal scores. This comparison is a numerical and algebraic check. The [Lean examples](../formal/Direction/Scope.lean) separately show why maximal delay and detectability matter.

## Check the distribution

From the paper directory run

```sh
python3 verification/check_release.py
```

This standard-library check verifies the asset list, checksums and agreement of each ZIP member with its source. It reports unexpected entries in `release/`, including hidden files and directories, and rejects the distribution if any are present. The Lean archive contains 47 files and the manuscript archive contains five. The two copies of the BibTeX file and the CC BY text must agree. The Lean package includes the full Apache licence and a copy of the repository's Paper III citation record.

The [citation file](../formal/CITATION.cff) passed CFF 1.2.0 schema validation. A sample bibliography compiled with both [BibTeX entries](../paper/CITATION.bib) from each ZIP produced identical references. In separate test copies, the distribution check rejected a missing Apache licence, mismatched CC BY texts, changed citation records, duplicate archive entries, an unexpected attachment and a hidden directory.

## Rebuild the PDFs

The [manuscript instructions](../README.md#manuscript) explain how to rebuild the paper and figure.

Tectonic 0.17.0 generated the supplied PDF. The revised source ZIP also compiled with pdfLaTeX from TeX Live 2026, both with the included figure and with the figure rebuilt from TikZ. Each build produced 24 pages with the same bookmark destinations and external link targets. The supplied PDF passed checks for 24 pages and bookmarks, 11 numbered statements mapped to Lean, and the internal citation links and external targets for 21 references. Matching links establishes consistency with the bibliography. The scientific interpretation and priority of the results require separate review.

In the test environment, the following commands reproduced both PDFs byte for byte in a second extraction of `direction-source.zip`. They use the same Tectonic resource cache and the original build timestamp. Other TeX or font versions may produce different bytes.

```sh
cd direction-source
export TZ=UTC SOURCE_DATE_EPOCH=1797956920
tectonic --untrusted --only-cached clock-window.tex
tectonic --untrusted --only-cached direction-window.tex
```
