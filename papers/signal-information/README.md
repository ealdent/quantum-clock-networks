# Exact Graph Optimization of Holevo Information and Counterexamples to Pairwise Fidelity Monotonicity

**Working draft for verification** by [Jason Adams](https://github.com/ealdent). Independent human review is pending.

[Read the paper](release/signal-information.pdf) · [Download the LaTeX and figure](release/signal-information-source.zip) · [Download the standalone Lean project](release/signal-information-lean.zip) · [Check the files](release/SHA256SUMS) · [Authorship and AI contributions](AUTHORSHIP.md) · [Licences and citation](#licences-and-citation)

## Summary

How much information can signals carry when some pairs must have at least a specified root fidelity? Fix positive prior probabilities $p_i$. Maximize the von Neumann entropy $S(G)$ over real positive semidefinite matrices with $G_{ii}=p_i$ and $G_{ij}\ge\sqrt{p_i p_j}\,c_{ij}$ on the specified pairs. This gives the maximum Holevo information over all separable output spaces, including mixed signals. Real unit vectors in $\mathbb{C}^n$ attain it. This is an information bound for one measurement and can exceed what a single measurement extracts.

- **Graph optimum and equality** ([Theorem 2](release/signal-information.pdf#page=3) and [Theorem 7](release/signal-information.pdf#page=13)). For thresholds below one, the real maximizer is unique and positive definite. Its logarithm gives a bound for arbitrary complex competitors. In finite dimensions, optimal mixed signals consist of the optimal pure vectors with a common auxiliary state on each connected component of the positive multipliers. Exact attainment then needs at least $n$ dimensions. Unit thresholds can first be contracted.
- **Exact overlaps** ([Corollary 1](release/signal-information.pdf#page=15)). With feasible exact pure overlaps, thresholds below one and no dimension cap, the relaxed optimum is unchanged exactly when the optimizer matches every prescribed magnitude. On the path and four-cycle examples, fixing only edge magnitudes costs nothing. Requiring the other overlaps to vanish strictly lowers the maximum. A [rank-two example](release/signal-information.pdf#page=16) explains why the dimension-constrained problem needs complex Gram matrices and magnitude bounds.
- **Deformations and capacity** ([Theorems 3–5](release/signal-information.pdf#page=3)). A lower entropy bound for nonpositive off-diagonal entries and the upper graph bound give counterexamples to both directions of the [Jozsa–Schlienz conjecture](https://arxiv.org/pdf/quant-ph/9911009#page=10). The examples also follow from [Berry and Sanders](https://arxiv.org/pdf/quant-ph/0305059#page=10). The [ATLAS contribution](https://github.com/facebookresearch/atlas-lean/pull/50452) gives the equal-prior comparison for the change from $1/2$ to $5/8$. Proving the uniform prior optimal for both alphabets establishes a capacity increase of $\tfrac14\log(32/27)$ nats.
- **Four-state obstruction** ([Theorem 6](release/signal-information.pdf#page=4)). [Fannes and collaborators](https://arxiv.org/pdf/1104.2271#page=7) already show that positivity of the root-fidelity matrix can fail for four states. On the signed cycle, both the Gram matrix and its entrywise modulus are positive definite, yet taking the modulus strictly decreases entropy. Their three-state conjecture is unaffected. The [external proof report](https://www.trureturing.org/research/fannes-demelo-roga-zyczkowski-2012-root-fidelity-holevo-bound/) describes an unfinished audit. We have not independently audited that work.

## From the paper to the proofs

The [standalone index](formal/theorems.tsv) maps 32 declarations to the [18-page manuscript](release/signal-information.pdf). The [inventory](formal/inventory.tsv) records source lines, axiom sets and signature hashes for 106 named theorems. [Table 2](release/signal-information.pdf#page=17) explains the scope of each set of declarations. The [verification record](verification/) gives the reproducible checks.

| Pages | What the standalone archive checks | Selected Lean declarations |
| --- | --- | --- |
| 2, 6–7, 13 | Matrix Gibbs inequality, phase alignment and block domination | [matrix_gibbs_variational](formal/SignalInfo/VonNeumann.lean#L382-L503) · [dual_certificate](formal/SignalInfo/VonNeumann.lean#L609-L719) · [BlockDomination.domination](formal/SignalInfo/Domination.lean#L48-L54) |
| 3, 8–9 | Feasibility, optimality, uniqueness and real signals with the exact optimal Gram matrix | [feasible_strict_point](formal/SignalInfo/JozsaSchlienzOpt.lean#L186-L266) · [maximizer_kkt](formal/SignalInfo/JozsaSchlienzOpt.lean#L1543-L1752) · [jozsa_schlienz_exact](formal/SignalInfo/JozsaSchlienzOpt.lean#L1765-L2131) |
| 3–4, 9–10 | Minimum entropy and D1/D2 matrix comparisons | [negative_offdiag_min_entropy](formal/SignalInfo/VonNeumann.lean#L789-L924) · [D1](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L208-L242) · [D2](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L257-L275) |
| 4, 10–11 | Capacity bounds, uniform attainment and strict gain | [mbStates_capacity_le](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L341-L350) · [mbStates_uniform_entropy](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L352-L365) · [defStates_capacity_exact](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L446-L567) · [capacity_increase](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L573-L588) |
| 4, 11–12 | Four-state realization, strict entropy chain and maximum | [fannes_four_state_counterexample](formal/SignalInfo/FannesCounterexample.lean#L463-L569) · [fannes_four_cycle_gibbs_optimum](formal/SignalInfo/FannesCounterexample.lean#L655-L733) |

### Companion proofs in the repository

The [finite mixed-state proof](../../studies/frontiers/MIXED.md) uses a basis measurement to prove the weighted Gibbs bound. It covers [the optimum through unit thresholds](../../studies/frontiers/signal-information/Optimum.lean#L82), [real vectors and replacement](../../studies/frontiers/signal-information/Replacement.lean#L12), [arbitrary graphs](../../studies/frontiers/signal-information/PartialGraph.lean#L58) and [uniqueness](../../studies/frontiers/signal-information/Loss.lean#L48). The companion library also proves the [strict gain criterion for nonnegative Gram matrices](../../studies/frontiers/signal-information/Gain.lean#L102) and a [four-signal comparison](../../studies/frontiers/signal-information/Extremes.lean#L75). These modules are checked separately from the ZIP.

The paper supplies the full three-state classification, Golden–Thompson argument, separable limit, deficiency and equality proofs, exact-overlap criterion, closed-form graph families and rank example. The path optimum is numerical. See the [scope and attribution statement](AUTHORSHIP.md).

## Licences and citation

| Material | Licence |
| --- | --- |
| Manuscript PDF, LaTeX, TikZ figure, written derivations and explanatory documentation | [Creative Commons Attribution 4.0 International](paper/CC-BY-4.0.txt) (`CC-BY-4.0`) |
| Lean definitions and proofs, build configuration, theorem inventories, Python verification code and numerical experiments | [Apache License 2.0](formal/LICENSE) (`Apache-2.0`) |

For the mathematical results, cite Jason Adams (2026), *Exact Graph Optimization of Holevo Information and Counterexamples to Pairwise Fidelity Monotonicity*. When using the formalization, please also cite the **Lean verification package, version 0.1.0**. [BibTeX entries](paper/CITATION.bib) · [Citation File Format record](formal/CITATION.cff) · [Provenance notice](formal/NOTICE.md).

## Reproduce the results

Download the four files in [release/](release/) and verify checksums with `sha256sum -c SHA256SUMS` (Linux) or `shasum -a 256 -c SHA256SUMS` (macOS).

### Lean

Extract [signal-information-lean.zip](release/signal-information-lean.zip) in an empty directory (requires Python 3.10+, Git, Lean 4.24.0 with Lake, and network access on first use to fetch Mathlib `v4.24.0`):

```sh
cd signal-information-lean
python3 verify.py --cache --fresh
```

To verify offline against a precompiled Mathlib `v4.24.0` package directory:

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

For the separate finite mixed-state development, follow the [repository setup](../../studies/frontiers/README.md#how-to-reproduce-the-checks) and run `python3 tools/verify_frontiers.py --only lean` from the repository root.

### Manuscript

Extract [signal-information-source.zip](release/signal-information-source.zip) and build with Tectonic (`tectonic --untrusted signal-information.tex`) or pdfLaTeX (two passes). To rebuild the vector figure from TikZ, compile `signal-figures.tex` first.

### Numerical and exact-rational checks

From this paper directory, run the following with Python 3.10+ using the standard library.

```sh
python3 -W error verification/check_signal_information.py
python3 verification/check_release.py
```
