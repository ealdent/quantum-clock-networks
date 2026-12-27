# Verification record

These automated checks cover the [working draft](../release/programmable-measurements.pdf), [source archive](../release/programmable-source.zip) and [Lean archive](../release/programmable-lean.zip) identified by the [asset checksums](../release/SHA256SUMS). The Lean, numerical and release checks were rerun on 27 December 2026. Independent human verification is pending.

The [archive checker](check_release.py), [Lean verifier](../formal/verify.py) and [numerical checks](check_programmable.py) use [Apache 2.0](../formal/LICENSE). This guide uses [CC BY 4.0](../paper/CC-BY-4.0.txt).

## Rebuild the formal results

From a fresh extraction of [programmable-lean.zip](../release/programmable-lean.zip), run with Python 3.10+, Git, Lean 4.24.0 and Lake:

```sh
cd programmable-lean
python3 verify.py --cache --fresh
```

Offline verification against a local precompiled Mathlib `v4.24.0` package tree (pinned to Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` in [lake-manifest.json](../formal/lake-manifest.json)) ran via:

```sh
python3 -B verify.py --direct --fresh
```

| Check | Outcome |
| --- | --- |
| Source checksums before and after compilation | 19 files matched (all 20 files including `SHA256SUMS` match the Lean ZIP). |
| Forbidden-token hygiene scan | Zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` in comment-stripped Lean sources. |
| Build with `--trust=0 -DwarningAsError=true` | All 6 local modules (`ProgMeas.Basic`, `ProgMeas.Dilation`, `ProgMeas.LowerBound`, `ProgMeas.UpperBound`, `ProgMeas.Main`, `ProgMeas`) compiled cleanly. |
| [Transitive axiom audit](../formal/Audit.lean) of the compiled modules | 583 local constants checked. No local axioms or forbidden transitive dependencies reported. |
| Kernel replay (`Lean.Environment.replay`) | Lean 4.24.0's kernel accepted all 583 local constants across all 6 project modules again from scratch. |
| [Theorem inventory](../formal/inventory.tsv) | All 199 named theorems and lemmas matched their source locations, printed signature SHA-256 digests and sorted axiom sets. |
| [Paper index](../formal/theorems.tsv) | All 39 paper-mapped `#print axioms` queries reported exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`). |

The recorded output is archived in [logs/lean.txt](logs/lean.txt). The one line that names the local Mathlib package tree is shortened to its path inside this repository.

## Independent numerical checks

[check_programmable.py](check_programmable.py) ran under Python 3.12.16 with NumPy 2.3.5 and `-W error` (full output in [logs/check_programmable.txt](logs/check_programmable.txt)):

1. **Exponent verification ($d = 2,\dots,8$):** Verified `max_k k(d - k) == floor(d^2 / 4)`, rank-1 exponent `d(d - 1) / 2` strictly inside Pérez-García's interval `[(d - 1)/2, d(d - 1)]`, and comparison against `SU(d)` unitary exponent `(d^2 - 1) / 2`.
2. **Naimark phase-kickback dilation and single-query error:** Explicitly constructed the dilated unitary $W$ on $\mathbb{C}^d \otimes \mathbb{C}^m$ for depolarized noisy detectors across $(d,r) \in \{(2,(1,1)), (3,(1,2)), (3,(1,1,1))\}$ and $\delta \in \{10^{-1}, 10^{-2}, 10^{-4}\}$, confirming exact compression $J^\dagger W J = \sum_j z_j E_j$, and single-query bound $\|WJ - JU_P\|_{\mathrm{op}} \le \sqrt{2m\delta}$.
3. **Reuse of one program register across five queries.** Each of nine trials used a single purification of a mixed three-dimensional program. Each query was followed by a random system unitary, in the order specified by Proposition 9. With $\delta = \tfrac12\sum_j\|E_j - P_j\|_{\mathrm{op}}$, the single-query operator error stayed below $\sqrt{2m\delta}$ and the vector drift after each call $t=1,\dots,5$ stayed below $t\sqrt{2m\delta}$. The largest five-query drift was $0.847$ against a bound of $3.301$.
4. **Coordinatewise randomized rounding on $U(X) = \sqrt{I+X^2}+X$.** For each $q=2,4,6$, the test covered five cell midpoints with $h=2^{-4},\dots,2^{-8}$ and ten random offsets with $h=2^{-5}$. All 45 cases satisfied $\|X\|_F\le 1/8$ and $\sqrt{2q}\,h\le 1/4$. Each effect had Frobenius error at most $42qh^2$, and half the sum of the operator errors, an upper bound on total variation, was at most $21mqh^2$. From $h=2^{-6}$ to $2^{-8}$, the observed log-log slopes of this upper bound at midpoints were $2.000$ for randomized rounding and $1.000$ for deterministic nearest-grid rounding.
5. **Spectral threshold convexification:** Decomposed 50 random binary POVMs each for $d \in \{2, 3, 4, 6\}$ into $\le d + 1$ rank-$(k, d-k)$ projective measurements with maximum reconstruction error approximately $2.28 \times 10^{-15}$.

## Release distribution and PDF checks

From the paper directory run:

```sh
python3 -B verification/check_release.py
```

This standard-library checker validates `release/SHA256SUMS`, rejects unexpected or hidden files in `release/`, checks byte-for-byte agreement between `programmable-lean.zip` (20 files) and `formal/`, checks byte-for-byte agreement between `programmable-source.zip` (5 files) and `paper/`, and confirms identical `CC-BY-4.0.txt` and `CITATION.bib` across both packages.

Tectonic 0.17.0 built [scaling-architecture.pdf](../paper/scaling-architecture.pdf) and the 20-page A4 manuscript [programmable-measurements.pdf](../release/programmable-measurements.pdf) with zero overfull `\hbox` warnings and no undefined references.

## Citation records

The bibliography has 20 entries carrying 17 DOIs and 17 arXiv identifiers. Each DOI was compared with its Crossref record and each arXiv identifier with its arXiv record (authors, title, venue, volume, pages or article number, year). All agree. Crossref spells the title of Kubicki, Palazuelos and Pérez-García as "No-Programing Theorem"; the manuscript uses the arXiv spelling. The journal title of Dušek and Bužek differs from the title of its arXiv version.
