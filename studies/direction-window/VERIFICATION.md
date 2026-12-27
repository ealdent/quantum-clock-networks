# Verification record

[Manuscript](direction-window.pdf) · [Proof project](direction-lean.zip) · [Theorem map](lean/theorems.tsv) · [Reproduction commands](README.md)

These are automated and AI-assisted checks of the local draft, conducted on macOS arm64. They do not substitute for an independent scientific review.

## Proof package

### Fresh build on 22 December 2026

**Passed.** The [standalone archive](direction-lean.zip) with the digest below built outside the repository. The [verification output](lean-report.txt) preserves the summary lines and all 64 individual `#print axioms` reports. Routine cache and per-module progress lines are omitted.

The test used a separate official Lean 4.24.0 installation, Python 3.15.3, an isolated home directory and no inherited Lean or Lake search paths. The pinned nine upstream checkouts and public Mathlib cache were fetched separately. The test started with a new extraction, those third-party dependencies, and no compiled project objects. From the extracted `direction-lean/` directory the command was

```sh
python3 -Bu verify.py --cache --fresh
```

The verifier matched all nine revisions, including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. It used 3,063 cached upstream files. The package and toolchain supplied the entire Lean search path. No symlinks pointed outside the package in its Lake directory. All 40 archived files matched the ZIP after verification. A first run without these dependencies needs network access.

Lean built 30 project modules with warnings as errors. The joint `--trust=0` import and transitive audit checked 2,419 local constants. All 1,032 named proofs matched the expected source locations, printed signatures and axiom sets. Each of the 64 paper entries used exactly `propext`, `Classical.choice` and `Quot.sound`. No other axioms appeared in the audit.

### What the package compares

- The [inventory](lean/inventory.tsv) lists 1,032 named results. The [project-side check](../../tools/direction_package.py) matched the verbatim proof bodies to their original locations and found all named dependencies recorded in the project inventory. Starting at the 64 [paper entries](lean/theorems.tsv), the recorded proof links reach 985 results including the starting points. The remaining 47 support results are present alongside those excerpts. This graph tracks named proofs. A complete build is also necessary for definitions, elaboration and imported instances.
- The package includes material from 280 original project modules grouped by topic. The [audit](lean/Audit.lean) checks the local environment, including definitions and private and generated declarations. The inventory checks printed theorem signatures, source positions and axiom sets. The verifier also runs `#print axioms` on every paper entry. See the [checks and trust assumptions](lean/README.md#audit-and-trust).
- In separate temporary copies, the freshness check rejected a pre-existing project object and the checksum check rejected a modified source. The audit rejected a test module with an added axiom. Removing a dependency from a copy of the name set also caused the project-side check to fail. No test fixtures are in the archive.

### Relationship to the larger clock project

The clean repository audit at `776775d` compiled 2,762 modules. Its joint import with `--trust=0` checked 13,109 named results and 27,090 dependency links. All 1,155 archived axiom reports agreed. The supplied Lean examples elaborated and no unexpected axiom was reported.

The subsequent repeated-date extension at `0534f33` added 16 modules and 63 named results, with no affected downstream modules. These passed incremental verification. A comparison with the earlier snapshot found every existing [inventory](../lean-audit.tsv) row unchanged. The combined inventory has 13,172 named results across 2,778 modules and 27,225 links. The focused paper package includes all 63 later results. Its declarations are already counted in those totals.

## Manuscript and examples

The following review files are from the local draft at Git revision `831f973`. The ZIP archives contain neither the parent repository nor build caches.

| File | SHA-256 |
| --- | --- |
| [Paper](direction-window.pdf) | `d679dd880cd90251abb384ebaec9575d8b915b6e78fe5a210b2fc4880f32a60e` |
| [LaTeX source](direction-source.zip) | `0de860f04eb5ac75b22960877944e37fbd186bd4d3de8c1d09b75df475ae9508` |
| [Lean project](direction-lean.zip) | `64fc8039774e3625ff8b256a07c451b1b863f070b3482f2e69eb8333f5081dc0` |

**Paper.** The LaTeX archive has one manuscript with an inline bibliography and the vector figure PDF. In a new directory, Tectonic 0.17.0 with its TeX resources cached reproduced the text and rendered pixels of all 24 pages at 72 dpi. The build log had no missing glyphs or overfull boxes. A separate build from the archive with pdfTeX 1.40.29 (TeX Live 2026) also gave 24 pages. Shell execution was disabled and the EPS conversion package noted the restriction. No conversion was needed. The [TikZ figure](clock-window.tex) was also compiled locally. Page images were inspected by Codex. This was a local test, with no arXiv processing.

Both engines preserved the contents outline, all 11 numbered statements at their indexed pages and all 21 cited works. The PDF has 26 internal citation links and 37 distinct external destinations. These targets match the source. This comparison detects missing links and drift in the page index. It does not check a publisher's live site. Primary text and metadata checks by AI still need human verification. For a repeatable check, from the repository root with PyMuPDF installed, run

```sh
python3 tools/direction_package.py --pdf studies/direction-window/direction-window.pdf
```

Disposable copies with a missing page, internal citation or external target failed this check.

**Numerical tests.** With Python 3.12.16, NumPy 2.3.5 and assertions enabled, [check_clock_delay.py](../formal/check_clock_delay.py) matched the [saved output](../formal/check_clock_delay.txt). It checks the real predecessor and phase change for dimensions 2 to 48. The small schedules cover 12,005 triples, 18,032 four-input lists with distinct dates, 28,665 four-input lists with repetitions and 147 five-date tests. It also checks two continuous generators with the same integer samples.

The regular permutation calculation (11) and the projection in the physical tensor product (4) agreed on ten schedules, including linearly dependent permutation operators. Both use Schur–Weyl duality. At six levels, the displayed five-date witness gives 0.5625838671. The numerical optimum for the list 0, 5, 10, 1, 6 is 0.5667659649. The latter number is a floating-point check. Only the first score has a proof here. See the [two calculations](../../explainer/index.html#emergence/742).

**Offline reader.** [The explainer](../../explainer/index.html#direction) regenerated consistently in a copy with the tracked inputs. The Chrome 159 test (`python3 tools/test_explainer.py --channel chrome --all`) exercised all selectable dimensions, the maximum, reversal, real gate, phase change, both degenerate return probabilities, shortened windows, reload, filters, article citations, the numerical check and links between paper and proofs. It compared 17,241 views with embedded sources at widths 1440 and 390 and 1,161 reading views at 320. No overflow, broken local links, console errors or external requests were reported. Chrome cancelled speculative media reads during navigation. All three playback and caption checks passed.

## Boundaries of this evidence

The analytic chain-based proof of the cutoff, the general trace formula (11), the perturbation argument for the lack of a noise margin and the explicit two-logarithm example are paper arguments. The formal cutoff and small-port converses use other routes. The [theorem map](lean/theorems.tsv) specifies the claim associated with each declaration. Exact vanishing of short returns is an assumption of the stability result. Neither the numerical calculations nor the Lean proofs determine optimal joint success for the entire first window in general.

All preparation and checks described here involved AI. The trust assumptions include Lean, the imported libraries, the software used for compilation and the interpretation of definitions. Checksums establish identity relative to this copy. They are unsigned. No independent human report of correctness or priority is claimed. See [contributions](AI-USE.md) and [outstanding review](READINESS.md).
