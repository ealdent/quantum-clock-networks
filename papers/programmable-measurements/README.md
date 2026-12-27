# Exact Program-Dimension Scaling for Universal Programmable Quantum Measurements

**Paper IV · Working draft for verification** by [Jason Adams](https://github.com/ealdent). Independent human review is pending.

[Read the paper](release/programmable-measurements.pdf) · [Download the LaTeX and figure](release/programmable-source.zip) · [Download the standalone Lean project](release/programmable-lean.zip) · [Check the files](release/SHA256SUMS) · [Authorship and AI contributions](AUTHORSHIP.md) · [Licences and citation](#licences-and-citation)

## How much memory does a universal quantum detector need?

A single fixed quantum measuring device receives a $d$-dimensional data state together with a $D$-dimensional program state that tells it which measurement to execute. Because of the quantum no-programming theorem, exact universal programming is impossible with finite memory. How large must the program dimension $D_*(\delta)$ be to reproduce every measurement in a target family within worst-case total variation error $\delta$ over all input states?

For ordered projective measurements on $\mathbb{C}^d$ with fixed outcome ranks $r_1,\dots,r_m$ summing to $d$, the exact asymptotic program dimension is

$$
 D_*(\delta) = \Theta\!\left(\delta^{-q/2}\right),
 \qquad
 q = d^2 - \sum_{j=1}^m r_j^2 = 2\sum_{1 \le i < j \le m} r_i r_j,
$$

where $q$ is the real dimension of the complex flag manifold $\mathrm{U}(d)/(\mathrm{U}(r_1)\times\cdots\times\mathrm{U}(r_m))$. Equivalently, the optimal program size is $\frac{q}{2}\log_2(1/\delta) + O(1)$ qubits with no logarithmic correction, even when arbitrary mixed quantum program states are permitted, and purely **classical randomized programs** diagonal in a fixed basis attain the matching upper bound.

Three consequences settle scaling questions in the literature:

- **Binary rank-$k$ projective measurements (Theorem 2).** For $0 < k < d$, $D_*(\delta) = \Theta(\delta^{-k(d-k)})$. Yoshida, Soeda, and Murao (*Quantum* **9**, 1750, 2025; arXiv:2401.10137v3, pp. 29–30) built a detector with $k(d-k)\log_2(1/\delta) + O(1)$ program qubits at fixed $d$ and conjectured that this cost is optimal. Theorem 2 establishes the conjectured scaling for fixed $d,k$ under the uniform worst-case condition. The existence and value of a leading multiplicative constant remain open.
- **Complete rank-1 projective measurements (Theorem 3).** For $d \ge 2$, $D_*(\delta) = \Theta(\delta^{-d(d-1)/2})$. For $d \ge 3$ this fixes the exponent inside the interval $[(d-1)/2,\, d(d-1)]$ left between the lower bound of Pérez-García (*Phys. Rev. A* **73**, 052315, 2006; arXiv:quant-ph/0602084) and the upper bound of D'Ariano and Perinotti (*Phys. Rev. Lett.* **94**, 090401, 2005). The qubit exponent $1$ was already known.
- **All binary POVMs (Theorem 4).** For the class of *all* two-outcome POVMs on $\mathbb{C}^d$ ($d \ge 2$), $D_*(\delta) = \Theta(\delta^{-\lfloor d^2/4\rfloor})$. An upper bound of this order is due to Yoshida, Soeda, and Murao (their Corollary 15, Eq. (149)). The matching lower bound, from the balanced rank-$(\lfloor d/2\rfloor,\lceil d/2\rceil)$ Grassmannian, is new.

### What earlier work already gives

Section 1.2 of the paper states, for each result, what was known before. Two points matter most:

- A short reduction (Remark 2 of the paper) shows that the unitary-programming lower bound of Hashimoto, Yoshida, and Murao (arXiv:2611.02441) already gives $D \ge c\,\delta^{-q/2}(\log(1/\delta))^{-3q/2}$ for every rank profile with $q>0$. The lower bound proved here removes the logarithmic factor, by a different argument. The randomized-rounding upper bound is their barycentric programming applied to measurement effects.
- For the $d$-outcome detectors covered by Pérez-García’s Theorem 1, packing complex projective space gives a lower bound with exponent $d-1$. For $d>2$, a binary rank-one test does not supply all $d$ labelled outcomes. The binary lower bounds here follow independently from Theorem 10.

These comparisons rest on the arXiv versions of the cited papers and are not part of the Lean formalization.

## From the paper to the proofs

The definitions and the numbered lemmas, propositions, and theorems of the manuscript, including the classical-program upper bounds, are proved in Lean 4.24.0 without appealing to external unitary-tomography theorems. The remarks and the statements about earlier work are not formalized. The [statement index](formal/theorems.tsv) maps 39 key declarations to manuscript pages; the [inventory](formal/inventory.tsv) records exact source locations, signature SHA-256 hashes, and axiom sets for all 199 named theorems across 583 kernel-replayed local constants.

| Pages | Question | Selected Lean proofs |
| --- | --- | --- |
| 3–4, 18 | Flagship scaling laws (Theorems 1–4) | [General projective](formal/ProgMeas/Main.lean#L29-L41) · [Yoshida–Soeda–Murao](formal/ProgMeas/Main.lean#L46-L65) · [Pérez-García](formal/ProgMeas/Main.lean#L70-L95) · [Binary POVMs](formal/ProgMeas/Main.lean#L100-L111) · [Classical programs](formal/ProgMeas/Main.lean#L117-L145) |
| 7 | Flag-manifold dimension & effect norm closeness | [Parameter dimension](formal/ProgMeas/Basic.lean#L138-L234) · [Effect operator closeness](formal/ProgMeas/Basic.lean#L552-L561) |
| 8–10 | Coherent query dilation & one-use trace bound | [Naimark dilation](formal/ProgMeas/Dilation.lean#L238-L319) · [Query error](formal/ProgMeas/Dilation.lean#L488-L672) · [Telescoping & POVM](formal/ProgMeas/Dilation.lean#L679-L1284) · [One-use bound](formal/ProgMeas/Dilation.lean#L1359-L1389) |
| 11–13 | Self-contained adaptive zoom-in lower bound | [Hoeffding bound](formal/ProgMeas/LowerBound.lean#L1224-L1351) · [Adaptive decoder](formal/ProgMeas/LowerBound.lean#L2843-L3067) · [Universal lower bound](formal/ProgMeas/LowerBound.lean#L3073-L3188) |
| 14–15 | Zero-series Sylvester chart & randomized rounding | [Sylvester Taylor](formal/ProgMeas/UpperBound.lean#L672-L768) · [Polar surjectivity](formal/ProgMeas/UpperBound.lean#L914-L1227) · [Compact atlas](formal/ProgMeas/UpperBound.lean#L1486-L1556) · [Universal upper bound, classical programs](formal/ProgMeas/UpperBound.lean#L2015-L2228) |
| 16 | All binary POVMs | [Spectral convexification](formal/ProgMeas/UpperBound.lean#L2312-L2509) · [Binary upper bound, classical programs](formal/ProgMeas/UpperBound.lean#L2542-L2756) · [Binary lower bound](formal/ProgMeas/UpperBound.lean#L2776-L2791) |

## Relation to the study in this repository

The Lean sources in [formal/](formal/) started from the archived study suite in [processed/programmable-measurements/](../../processed/programmable-measurements/), which formalizes [studies/frontiers/PROGRAMMING.md](../../studies/frontiers/PROGRAMMING.md). They were adapted for the standalone package: the module imports were renamed, a few proofs were edited, the `#print axioms` lines were replaced by the separate audit, and the classical-program statements were added. The two copies therefore differ and are verified separately. The archived suite is unchanged.

The study has since added results that are not part of this paper: the exponent for mixtures of projective measurements with a chosen number of outcome labels, and the exact distance of a three-outcome qubit measurement from that class. See the study note and [studies/frontiers/programmable-measurements/](../../studies/frontiers/programmable-measurements/).

## Licences and citation

These terms apply to the original contributions to Paper IV, to the extent the contributors hold the relevant rights.

| Material | Licence |
| --- | --- |
| Manuscript PDF, LaTeX, TikZ source, figure, written derivations and explanatory documentation | [Creative Commons Attribution 4.0 International](paper/CC-BY-4.0.txt) (`CC-BY-4.0`) |
| Lean definitions and proofs, build configuration, theorem inventories, Python verification code and numerical experiments | [Apache License 2.0](formal/LICENSE) (`Apache-2.0`) |

The [standalone notice](formal/NOTICE.md) identifies third-party dependencies, which retain their own terms. For the mathematical results, cite Jason Adams (2026), *Exact Program-Dimension Scaling for Universal Programmable Quantum Measurements*, Working draft, Paper IV in *Quantum clock networks*. When using the formalization, please also cite the **Lean verification package, version 0.1.0**. [BibTeX](paper/CITATION.bib) · [Citation File Format](formal/CITATION.cff).

## Reproduce the results

Download the four files in [release/](release/) and check them with `sha256sum -c SHA256SUMS` (Linux) or `shasum -a 256 -c SHA256SUMS` (macOS). These digests verify consistency with the supplied manifest and carry no external cryptographic signature.

### Lean

Extract [programmable-lean.zip](release/programmable-lean.zip) in an empty directory. The project needs Python 3.10+, Git, Lean 4.24.0 with Lake, and an internet connection for the pinned Mathlib cache on first use:

```sh
cd programmable-lean
python3 verify.py --cache --fresh
```

Inside this repository checkout (using the precompiled Mathlib cache in `papers/cycle-obstruction/formal/.lake/packages`), run:

```sh
cd formal
python3 -B verify.py --direct --fresh
```

See the [standalone proof guide](formal/README.md), [axiom audit](formal/Audit.lean) and [verification record](verification/README.md).

### Manuscript

Extract [programmable-source.zip](release/programmable-source.zip). The [manuscript](paper/programmable-measurements.tex) embeds its bibliography, and the [vector figure](paper/scaling-architecture.pdf) is supplied alongside its [TikZ source](paper/scaling-architecture.tex). Rebuild with Tectonic (`tectonic --untrusted scaling-architecture.tex && tectonic --untrusted programmable-measurements.tex`) or two passes of `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error programmable-measurements.tex`.

### Numerical checks and release integrity

From this paper's directory, with NumPy installed:

```sh
python3 -m pip install -r verification/requirements.txt
python3 -W error -B verification/check_programmable.py
python3 -B verification/check_release.py
```

The [numerical log](verification/logs/check_programmable.txt) tabulates the exponents for $d = 2,\dots,8$ and checks Naimark phase-kickback dilations with the single-query bound, the accumulation bound after each of five queries that reuse one mixed program register, the Frobenius and total variation bounds for 45 rounding cases, empirical log-log slope `2.000` for coordinatewise randomized rounding vs. `1.000` for deterministic nearest-grid rounding, and spectral threshold convex decompositions to machine precision (`< 3e-15`).
