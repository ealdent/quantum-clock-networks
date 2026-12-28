# Verification record

These automated checks cover the [working draft](../release/signal-information.pdf), [source archive](../release/signal-information-source.zip) and [Lean archive](../release/signal-information-lean.zip) identified by the [asset checksums](../release/SHA256SUMS). The checks were run on 27 December 2026. Independent human review is pending.

The [archive checker](check_release.py), [Lean verifier](../formal/verify.py) and [numerical experiments](check_signal_information.py) use [Apache 2.0](../formal/LICENSE). This guide uses [CC BY 4.0](../paper/CC-BY-4.0.txt).

## Rebuild the formal results

From a fresh extraction of `signal-information-lean.zip` run:

```sh
cd signal-information-lean
python3 verify.py --cache --fresh
```

Or offline against a precompiled Mathlib `v4.24.0` package directory:

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

| Check | Outcome |
| --- | --- |
| Source checksums before and after compilation | 20 files matched; all 21 archive files including `SHA256SUMS` match `signal-information-lean.zip`. |
| Forbidden-token scan | Zero `sorry`, `admit`, `native_decide`, `axiom`, or `unsafe` tokens outside comments. |
| Build with `--trust=0 -DwarningAsError=true` | 7 local modules compiled cleanly under Lean 4.24.0 (`arm64-apple-darwin23.6.0`). |
| [Transitive axiom audit](../formal/Audit.lean) | 251 local constants checked across all 7 modules; zero local axioms or non-standard dependencies. |
| Kernel replay (`Lean.Environment.replay`) | Lean's kernel accepted all 7 modules and all 251 local constants again directly. |
| [Theorem inventory](../formal/inventory.tsv) | All 106 named theorems matched their module, line ranges, sorted axioms and SHA-256 signature digests. |
| [Paper index](../formal/theorems.tsv) | All 32 explicit `#print axioms` paper links reported exactly `propext`, `Classical.choice`, `Quot.sound`. |

[The verification log](logs/lean.txt) records the fresh offline run from the extracted archive. The nine local dependency checkouts were compared separately with the commits in [lake-manifest.json](../formal/lake-manifest.json). The standalone proof covers the exact real Gram realization, KKT conditions, matrix comparisons and capacity results listed in [Table 2](../release/signal-information.pdf#page=17).

The [finite mixed-state argument](../../../studies/frontiers/MIXED.md) is a separate Lean development. Follow the [parent repository instructions](../../../studies/frontiers/README.md#how-to-reproduce-the-checks), then run `python3 tools/verify_frontiers.py --only lean` from the repository root. That proof uses a basis measurement. The manuscript supplies the Golden–Thompson argument, separable limit, deficiency identity, equality classification, exact-overlap criterion and dimension example.

## Numerical and exact-rational checks

[check_signal_information.py](check_signal_information.py) runs on the Python 3.10+ standard library alone (no NumPy/SciPy dependency):

```sh
python3 -W error verification/check_signal_information.py
```

The [recorded run](logs/check_signal_information.txt) used Python 3.12.16. For the four uniform three-state examples the script constructs the weighted matrices over the rationals, compares the coefficients of each characteristic polynomial with the product over the claimed roots including multiplicities, and checks the purity from the entries. It also tests a complex off-diagonal phase, negative and empty threshold sets and a rank-two example.

The remaining checks use floating point. They cover the prior grid for both capacities, seven signed cycles, the path optimum, six complete graphs and 24 seeded mixed ensembles. The free path entry was $0.1039397786$ and the entropy was $0.7181075988$ nats. The largest absolute primal–dual gap was $6.64\times10^{-14}$ on Python 3.12.16 and $7.69\times10^{-14}$ on Python 3.15.3. The script checks tolerances, including $10^{-9}$ for the mixed cases. Its last printed digits can vary by interpreter. These finite examples do not prove the general inequalities.

## Check the release distribution

```sh
python3 verification/check_release.py
```

The checker verifies the release hashes, archive file lists, regular-file metadata, byte-for-byte agreement with the sources and shared licence and citation files. It also checks that all 23 distinct public proof tags in the manuscript occur in the standalone index. It does not run the Lean verifier or typeset the manuscript.

To rebuild the released PDF, extract the source ZIP and run `tectonic --untrusted signal-information.tex` in its directory. To regenerate the included vector figure, first compile `signal-figures.tex` the same way. The 18-page rebuild using the included figure and the rebuild using a regenerated figure gave identical extracted text. PDF metadata can vary across builds.
