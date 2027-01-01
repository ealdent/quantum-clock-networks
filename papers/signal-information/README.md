# Sharp Bounds for Holevo Information, Root Fidelity and Block Dephasing

**[Version 0.2.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/signal-information-v0.2.0) · Working draft for verification** by [Jason Adams](https://github.com/ealdent). Independent human review is pending.

[Read the paper](release/signal-information.pdf) · [Editable LaTeX and figure](release/signal-information-source.zip) · [arXiv source ZIP](release/signal-information-arxiv.zip) · [Draft metadata](paper/arxiv-metadata.txt) · [Download the standalone Lean project](release/signal-information-lean.zip) · [Check the files](release/SHA256SUMS) · [Authorship and AI contributions](AUTHORSHIP.md) · [Licences and citation](#licences-and-citation)

## Summary

How much information can signals carry when some pairs must have at least a specified root fidelity? Fix positive prior probabilities $p_i$. Maximize the von Neumann entropy $S(G)$ over real positive semidefinite matrices with $G_{ii}=p_i$ and $G_{ij}\ge\sqrt{p_i p_j}\,c_{ij}$ on the specified pairs. This gives the maximum Holevo information over all separable output spaces, including mixed signals. Real unit vectors in $\mathbb{C}^n$ attain it. The Holevo quantity bounds the information available in a single measurement, which can be strictly smaller.

### Relation to earlier work

The pure-state result answers [Jozsa and Schlienz’s optimization question](https://arxiv.org/pdf/quant-ph/9911009#page=11) with fixed priors and unrestricted output dimension. [Proposition 3 in Appendix A](release/signal-information.pdf#page=22) proves that the full family of finite-dimensional optimal values is equivalent to the finite-graph case of [Güneysu, Milatovic and Truc’s trace inequality](https://arxiv.org/pdf/1306.6062#page=18), first posted in 2013 and [published in 2014](https://doi.org/10.1007/s11118-013-9381-6).

The paper translates that inequality into an attainable signal design and proves the converse. At a fixed prior, a real pure ensemble can replace any mixed ensemble without decreasing any pairwise root fidelity or the Holevo information. The classification of all finite-dimensional optimizers for thresholds below one requires a separate equality argument. We found no earlier statement of this general replacement or classification. Historical priority remains unconfirmed.

### Sharp bounds in finite dimensions

- [Theorem 8, p. 17](release/signal-information.pdf#page=17). For a fixed positive prior, maximize **any nonnegative weighted sum of pairwise root fidelities** at a prescribed Holevo information $S_0$. The answer is a linear objective on a compact convex set of real Gram matrices. Real pure signals attain the maximum at exactly $S_0$.
- [Theorem 9, p. 18](release/signal-information.pdf#page=18). Draw two labels independently and condition on their being different. For mean root fidelity $A$ and $n\ge2$ labels, the information ceiling is $h_n((1+(n-1)A)/n)$. Here $h_n(a)$ is the entropy of one probability $a$ and $n-1$ equal remaining probabilities. The uniform prior attains the ceiling even when the prior is free. The proof also gives a bound that depends on the prior.
- [Theorem 10, p. 19](release/signal-information.pdf#page=19). Dephasing into $n$ blocks gains at least $\log n-h_n((1+b)/n)$ in entropy, where $b$ sums the trace norms of all off-diagonal blocks, counting both directions. Equality is attainable throughout $0\le b\le n-1$ for every choice of nonempty finite blocks.

The last two bounds share a family of optimizers and a [one-page proof by a polar observable](release/signal-information.pdf#page=24). [Appendix C](release/signal-information.pdf#page=25) derives the same inequalities from variances and proves the weighted optimum by convex separation. The [proof guide](verification/README.md#sharp-bounds-in-lean) traces the dependencies of each argument. The [priority review](SHARP-PRIORITY.md) separates earlier special cases and underlying inequalities from the full statements.

### Results

- **Graph optimum and equality** ([Theorem 2](release/signal-information.pdf#page=3) and [Theorem 7](release/signal-information.pdf#page=13)). For thresholds below one, the real maximizer is unique and positive definite. Its logarithm gives a bound for arbitrary complex competitors. In finite dimensions, optimal mixed signals consist of the optimal pure vectors with a common auxiliary state on each connected component of the positive multipliers. Exact attainment then needs at least $n$ dimensions. The value and replacement results also allow unit thresholds.
- **Exact overlaps** ([Corollary 1](release/signal-information.pdf#page=15)). With feasible exact pure overlaps, thresholds below one and no dimension cap, the relaxed optimum is unchanged exactly when the optimizer matches every prescribed magnitude. On the path and four-cycle examples, fixing only edge magnitudes costs nothing. Requiring the other overlaps to vanish strictly lowers the maximum. A [rank-two example](release/signal-information.pdf#page=20) explains why the dimension-constrained problem needs complex Gram matrices and magnitude bounds.
- **Deformations and capacity** ([Theorems 3–5](release/signal-information.pdf#page=3)). A lower entropy bound for nonpositive off-diagonal entries and the upper graph bound give counterexamples to both directions of the [Jozsa–Schlienz conjecture](https://arxiv.org/pdf/quant-ph/9911009#page=10). The examples also follow from [Berry and Sanders](https://arxiv.org/pdf/quant-ph/0305059#page=10). The [ATLAS contribution](https://github.com/facebookresearch/atlas-lean/pull/50452) gives the equal-prior comparison for the change from $1/2$ to $5/8$. Proving the uniform prior optimal for both alphabets establishes a capacity increase of $\tfrac14\log(32/27)$ nats.
- **Four-state obstruction** ([Theorem 6](release/signal-information.pdf#page=4)). [Fannes and collaborators](https://arxiv.org/pdf/1104.2271#page=7) already show that positivity of the root-fidelity matrix can fail for four states. On the signed cycle, both the Gram matrix and its entrywise modulus are positive definite, yet taking the modulus strictly decreases entropy. Their three-state conjecture is unaffected. The [external proof report](https://www.trureturing.org/research/fannes-demelo-roga-zyczkowski-2012-root-fidelity-holevo-bound/) describes an unfinished audit. We have not independently audited that work.

## From the paper to the proofs

The [standalone Lean archive](release/signal-information-lean.zip) contains all 177 modules, including the companion proofs. Its [paper index](formal/theorems.tsv) maps 137 declarations to the [27-page manuscript](release/signal-information.pdf). The [inventory](formal/inventory.tsv) records source lines, axiom sets and signature hashes for 871 named theorems. See [Section 9](release/signal-information.pdf#page=20) and the [verification record](verification/) for the scope of the checks.

| Pages | What the standalone archive checks | Selected Lean declarations |
| --- | --- | --- |
| 2, 7–8, 14 | Matrix Gibbs inequality, phase alignment and block domination | [matrix_gibbs_variational](formal/SignalInfo/VonNeumann.lean#L382-L503) · [dual_certificate](formal/SignalInfo/VonNeumann.lean#L609-L719) · [BlockDomination.domination](formal/SignalInfo/Domination.lean#L48-L54) |
| 3, 8–9 | Feasibility, optimality, uniqueness and real signals with the exact optimal Gram matrix | [feasible_with_slack](formal/SignalInfo/JozsaSchlienzOpt.lean#L270-L282) · [maximizer_kkt](formal/SignalInfo/JozsaSchlienzOpt.lean#L1559-L1768) · [jozsa_schlienz_exact](formal/SignalInfo/JozsaSchlienzOpt.lean#L1781-L2147) |
| 3–4, 10 | Minimum entropy and D1/D2 matrix comparisons | [negative_offdiag_min_entropy](formal/SignalInfo/VonNeumann.lean#L870-L925) · [D1](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L208-L242) · [D2](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L257-L275) |
| 4, 11 | Capacity bounds, uniform attainment and strict gain | [mbStates_capacity_le](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L341-L350) · [mbStates_uniform_entropy](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L352-L365) · [defStates_capacity_exact](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L446-L567) · [capacity_increase](formal/SignalInfo/JozsaSchlienzCounterexamples.lean#L573-L588) |
| 4–5, 12–13 | Four-state realization, strict entropy chain and maximum | [fannes_four_state_counterexample](formal/SignalInfo/FannesCounterexample.lean#L463-L569) · [fannes_four_cycle_gibbs_optimum](formal/SignalInfo/FannesCounterexample.lean#L655-L733) |
| 17–19 | Weighted optimum and both sharp curves with attainment | [weightedVariational](formal/SignalInfo/Sharp/Variational.lean#L134) · [conditionalMaximum](formal/SignalInfo/Sharp/Conditional.lean#L146) · [dephasingBound and dephasingWitness](formal/SignalInfo/Sharp/Dephasing.lean#L38) |
| 24 | Both bounds directly from a polar observable | [polarObservable](formal/SignalInfo/Sharp/Observable.lean) · [momentEntropyBasis](formal/SignalInfo/Sharp/Moment.lean) · [direct proofs](formal/SignalInfo/Sharp/Direct.lean) |

### Companion proofs included in the archive

The [finite mixed-state proof](formal/SignalInfo/Mixed/Optimum.lean) uses a basis measurement to prove the weighted Gibbs bound. It covers [the optimum through unit thresholds](formal/SignalInfo/Mixed/Optimum.lean#L82), [real vectors and replacement](formal/SignalInfo/Mixed/Replacement.lean#L12), [arbitrary graphs](formal/SignalInfo/Mixed/PartialGraph.lean#L58) and [uniqueness](formal/SignalInfo/Mixed/Loss.lean#L48). The companion library also proves the [strict gain criterion for nonnegative Gram matrices](formal/SignalInfo/Mixed/Gain.lean#L102) and a [four-signal comparison](formal/SignalInfo/Mixed/Extremes.lean#L75). The archive includes the [strong concavity estimate](formal/SignalInfo/Mixed/Strong.lean) used to bound the distance to the optimizer.

[Proposition 3](release/signal-information.pdf#page=22) has a [Lean proof](formal/SignalInfo/GMT/Equivalence.lean) of all six implications between the four statements. The verifier checks the reductions independently of the existing mixed-state optimum. Applying the reverse implication to that optimum then gives the finite-graph trace bound. The [block representation](formal/SignalInfo/GMT/Representation.lean) allows singular block densities with positive block traces. For any rectangular factor $X=A^*A$, equation (23) gives both the entropy identity and the exact block norms. See the [proof map and verification instructions](verification/README.md#appendix-a-in-lean).

[Theorem 7(a)](formal/SignalInfo/Extension/LogOptimum.lean) covers positive trace-one operators on a complex Hilbert space with a countably infinite orthonormal basis. Lean checks both the optimum and replacement with trace-norm fidelities. The [logarithmic trace limit](formal/SignalInfo/Extension/LogTrace.lean) works even when the individual entropies are infinite. The [matrix proof](formal/SignalInfo/Extension/Extension.lean) also gives attainment in every finite dimension at least $n$.

[Theorem 7(b)](formal/SignalInfo/Extension/Deficiency.lean) gives the exact loss from the optimum for feasible finite-dimensional ensembles when all thresholds are below one. Lean checks the weighted fidelity slack, the relative entropy to the Gibbs state on the direct sum of supports, and the normalization term. Each is nonnegative.

[Theorem 7(c)](formal/SignalInfo/Extension/Rigidity.lean) classifies the equality cases under the same assumptions. Lean proves both directions, including the common isometry, a shared auxiliary state within each active component, orthogonal support across components and the dimension lower bound. At equality the [rank of the average](formal/SignalInfo/Extension/GoldenRank.lean) equals the sum of the individual ranks.

The [Golden–Thompson proof](verification/README.md#goldenthompson-proof-of-parts-b-and-c) and the measurement proof both check parts (b) and (c). The former proves the [general equality criterion](formal/SignalInfo/Extension/GoldenEquality.lean) and [bounds the squared commutator of the half-exponentials](formal/SignalInfo/Extension/GoldenDeficiency.lean) by twice the information deficit. It [derives the classification](formal/SignalInfo/Extension/GoldenRigidity.lean) for arbitrary signal ranks.

[Proposition 1](formal/SignalInfo/Extension/ThreeClass.lean) covers nonreal, positive and negative Bargmann products. [Corollary 1](formal/SignalInfo/Extension/Prescribed.lean) characterizes exact overlap constraints. The [graph proofs](verification/README.md#graph-families-and-dimension) cover complete graphs, vertex- and edge-transitive graphs of positive degree, and paths with general positive priors. Lean proves the [strict loss from fixing non-edges to zero](formal/SignalInfo/Extension/PrescribedExamples.lean) on both examples and the [rank-two obstruction](formal/SignalInfo/Extension/RankGap.lean).

Lean checks the optimized entropy over priors. The operational capacity interpretation relies on the coding theorem cited in the paper. The free path's decimal optimizer and value are numerical. See the [scope and attribution statement](AUTHORSHIP.md).

## Licences and citation

| Material | Licence |
| --- | --- |
| Manuscript PDF, LaTeX, TikZ figure, written derivations and explanatory documentation | [Creative Commons Attribution 4.0 International](paper/CC-BY-4.0.txt) (`CC-BY-4.0`) |
| Lean definitions and proofs, build configuration, theorem inventories, Python verification code and numerical experiments | [Apache License 2.0](formal/LICENSE) (`Apache-2.0`) |

For the mathematical results, cite Jason Adams (2027), *Sharp Bounds for Holevo Information, Root Fidelity and Block Dephasing*. When using the formalization, please also cite the **Lean verification package v0.2.0** and include the [archive SHA-256 digest](release/SHA256SUMS). [BibTeX entries](paper/CITATION.bib) · [Citation File Format record](formal/CITATION.cff) · [Provenance notice](formal/NOTICE.md).

## Reproduce the results

Download the PDF, three ZIPs and `SHA256SUMS` from the [v0.2.0 release](https://github.com/ealdent/quantum-clock-networks/releases/tag/signal-information-v0.2.0) into the same directory. Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from that directory. The earlier `signal-information-v0.1.0` tag contains the seven-module proof package.

### Lean

[Download the exact proof archive linked on page 1](https://raw.githubusercontent.com/ealdent/quantum-clock-networks/082861d0dd314c3528af3cf022bc4e3230ab6c16/papers/signal-information/release/signal-information-lean.zip). Its SHA-256 is `57407399965671443ae48ab12e34f5bb824645252d9b4107616df344982dec55`.

Extract [signal-information-lean.zip](release/signal-information-lean.zip) into an empty directory. With Python 3.10+, Git, Lean 4.24.0 and Lake, verify the entire archive, including the sharp bounds and all three appendices. The first run downloads the pinned Mathlib dependencies.

```sh
cd signal-information-lean
python3 verify.py --cache --fresh
```

For a fresh offline check with a precompiled Mathlib `v4.24.0` package directory, use

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

Both modes check the paper index, the two equality proofs, the six reductions in Appendix A, the polar tests and convex separation in Appendices B and C, and the full kernel replay. No repository checkout is required. The [standalone instructions](formal/README.md) describe the dependencies, repeat checks and how to locate a declaration. The [verification guide](verification/README.md#authoring-sources) also gives optional checks against the original source layout.

### Manuscript

The [arXiv source ZIP](release/signal-information-arxiv.zip) contains `signal-information.tex` and `signal-figures.pdf` at its root. The bibliography is inline. [Draft metadata](paper/arxiv-metadata.txt) is separate. Run pdfLaTeX from the extraction root until references settle.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error signal-information.tex
```

The [editable source distribution](release/signal-information-source.zip) adds the TikZ source, licence and citation file inside `signal-information-source/`. Build from that directory. See the [reproduction checks](verification/README.md#manuscript-and-arxiv-sources). This draft still awaits human review and an authorship decision. No arXiv submission has been made.

### Numerical and exact-rational checks

From this paper directory, run the following with Python 3.10+ using the standard library.

```sh
python3 -W error verification/check_signal_information.py
python3 verification/check_release.py
```
