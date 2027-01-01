# Verification record

The [standalone Lean archive](../release/signal-information-lean.zip) contains the complete Lean project for [Paper V](../release/signal-information.pdf), including the finite mixed-state results, the six implications in Appendix A, both equality proofs and the [sharp bounds](#sharp-bounds-in-lean) with their alternative proofs. The [release hashes](../release/SHA256SUMS) identify the draft, the [editable source](../release/signal-information-source.zip), the [arXiv ZIP](../release/signal-information-arxiv.zip) and the proof archive. [Version 0.2.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/signal-information-v0.2.0) expands the seven-module package at `signal-information-v0.1.0`. Independent human review is pending.

The [ZIP builder](build_archives.py), [archive checker](check_release.py), [standalone Lean verifier](../formal/verify.py), [companion export](export_companions.py), [authoring-source verifier](check_equivalence.py) and [numerical experiments](check_signal_information.py) use [Apache 2.0](../formal/LICENSE). This guide uses [CC BY 4.0](../paper/CC-BY-4.0.txt).

## Rebuild the formal results

Use Python 3.10+, Git, Lean 4.24.0 with Lake, a Unix-like shell and an internet connection for the first build. Extract the Lean ZIP into an empty directory. The following checks the **entire** library without a repository checkout.

```sh
cd signal-information-lean
python3 verify.py --cache --fresh
```

Lake retrieves the nine [pinned dependencies](../formal/lake-manifest.json). The verifier requests the cache for all 24 direct Mathlib imports. For subsequent checks in the same directory use `python3 verify.py`. The `--fresh` switch refuses an existing project build.

For an offline check in a new extraction, use an installed Lean binary and a trusted, precompiled Mathlib 4.24.0 package tree. The [standalone guide](../formal/README.md#offline-verification) explains the path layout and how the verifier handles partial caches.

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

### Evidence from the extracted archive

The [Lake run](logs/lean-lake.txt) and the [offline run](logs/lean.txt) used separate fresh extractions of the version 0.2.0 ZIP on Apple silicon on 1 January 2027. Both matched all nine pinned Git revisions. The Lake run used the Mathlib cache and the offline run used a precompiled dependency tree. Neither used prebuilt Paper V modules.

Both modes run the same audit, proof dependency checks, kernel replay and paper index checks. A successful run ends with `PASS  Signal information verification complete.`

| Check | Outcome |
| --- | --- |
| Sources | 191 files hashed before and after verification. The ZIP has 192 files including `SHA256SUMS`. |
| Import closure | [SignalInfo](../formal/SignalInfo.lean) imports all 177 modules, including 22 mixed-state, 14 Appendix A, 109 extension and 25 sharp-bound modules. |
| Offline compilation | Lean 4.24.0 compiled every module with `--trust=0 -DwarningAsError=true`. |
| [Transitive axiom audit](../formal/Audit.lean) | 1,909 local constants checked. No local axioms. Only `propext`, `Classical.choice` and `Quot.sound` allowed. |
| Kernel replay | Lean's kernel accepted all 1,909 local constants again. The verifier compares per-module counts and replays extra copies of identical generated `congr_simp` and `eq_1` lemmas under fresh names. |
| [Theorem inventory](../formal/inventory.tsv) | All 871 source theorems matched their module, line range, sorted axiom set and SHA-256 digest of the printed signature. |
| [Paper index](../formal/theorems.tsv) | All 137 independent `#print axioms` results agreed with the inventory. |
| [Proof dependencies](../formal/proof_links.py) | All six reductions are present. The Golden–Thompson proofs avoid the measured bound. Both polar tests avoid the graph optimum. The conditional separation proof takes the graph trace bound as input. Lean checks that the alternative proofs of rigidity and the sharp bounds give the same statements. |

The [finite mixed-state argument](../formal/SignalInfo/Mixed/Optimum.lean) proves the weighted Gibbs bound by a basis measurement. [Strong concavity](../formal/SignalInfo/Mixed/Strong.lean) and the [loss estimate](../formal/SignalInfo/Mixed/Loss.lean) give uniqueness of the real graph optimizer, including boundary cases. For the mathematical background see [Mixed states](../../../studies/frontiers/MIXED.md).

## Sharp bounds in Lean

[Section 7](../release/signal-information.pdf#page=17), [Appendix B](../release/signal-information.pdf#page=24) and [Appendix C](../release/signal-information.pdf#page=25) use finite matrices and natural logarithms. The archive includes 127 named theorems in `SignalRead.Sharp`, with 36 entries in the paper index. Root fidelity is $\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1$, the absolute inner product for pure signals.

**Fixed positive prior, Theorem 8.** [`weightedVariational`](../formal/SignalInfo/Sharp/Variational.lean#L134) uses arbitrary nonnegative weights on unordered pairs. [`dominatingGram`](../formal/SignalInfo/Sharp/VarGram.lean) applies the graph optimum to the actual fidelities. The program is compact and convex. [`exactLevel`](../formal/SignalInfo/Sharp/Variational.lean#L85) interpolates toward identical signals without lowering any entry. Real pure signals in dimension $n$ attain the optimum at exactly $S_0$, including both endpoints. The upper bound allows any finite output dimension and $\chi\ge S_0$.

**Independent unequal labels, Theorem 9.** For $n\ge2$, put $s=\sum_i p_i^2$. When $s<1$, the conditional mean is $A=\sum_{i\ne j}p_i p_j f_{ij}/(1-s)$. For the [unique inverse](../formal/SignalInfo/Sharp/Curve.lean#L57) $h_n(\alpha)=S_0$ on $[1/n,1]$, [`conditionalBound`](../formal/SignalInfo/Sharp/Conditional.lean#L99) gives

$$
\chi\ge S_0\quad\Longrightarrow\quad A\le\frac{\alpha-s}{1-s}\le\frac{n\alpha-1}{n-1}.
$$

[`conditionalMaximum`](../formal/SignalInfo/Sharp/Conditional.lean#L146) proves attainment of the rightmost value for uniform or freely chosen priors. For a specified nonuniform prior, discard zero-probability labels and apply Theorem 8 with $w_{ij}=2p_ip_j/(1-s)$. [Continuity](../formal/SignalInfo/Sharp/Prior.lean) extends the forward inequality to all priors, including point masses where conditioning is undefined.

**Block dephasing, Theorem 10.** [`blockMassRect`](../formal/SignalInfo/Sharp/BlockRect.lean#L51) identifies the zero-extended trace norms with those of the actual rectangular blocks. The sum counts both directions. [Padding](../formal/SignalInfo/Sharp/Blocks.lean), the [positive-mass reduction](../formal/SignalInfo/Sharp/BlockPositive.lean) and [a limit](../formal/SignalInfo/Sharp/BlockLimit.lean) cover unequal sizes, singular states and zero masses. [`dephasingBound`](../formal/SignalInfo/Sharp/Dephasing.lean#L38) gives the range and entropy cost. [`dephasingWitness`](../formal/SignalInfo/Sharp/Dephasing.lean#L55) attains equality at every $b\in[0,n-1]$ on every partition into nonempty blocks.

**Graph and exponential proofs.** After graph reduction, [`projectionEntropy`](../formal/SignalInfo/Sharp/Test.lean#L37) tests a rank-one projector on a scalar Gram matrix. The [direct proofs](../formal/SignalInfo/Sharp/Direct.lean) build a [Hermitian observable](../formal/SignalInfo/Sharp/Observable.lean) from independently chosen polar unitaries. Its first two diagonal block moments agree. The [moment bound](../formal/SignalInfo/Sharp/Moment.lean) uses this identity and only an upper bound on the spectrum. The [reference basis](../formal/SignalInfo/Sharp/DirectData.lean) allows zero eigenvalues. These two arguments use the weighted Gibbs bound. [Audit.lean](../formal/Audit.lean) checks that the direct results have the same types as `informationBound` and `dephasingBound`. [proof_links.py](../formal/proof_links.py) checks the intermediate steps and excludes the graph optimum and the scalar reductions from both direct arguments. The inversion and witnesses are shared.

**Variance proof of both curves.** [`polarVariance`](../formal/SignalInfo/Sharp/PolarVariance.lean) adds the second moment bound in the tested state. [`varianceMeasure`](../formal/SignalInfo/Sharp/VarianceMeasure.lean) preserves both moments, proves support inclusion for the outcome laws and applies the measured entropy inequality. [`slopeSumIntegral` and `binaryIntegral`](../formal/SignalInfo/Sharp/VarianceIntegral.lean) derive the integral formulas coordinate by coordinate, including zero masses. [`varianceIntegral`](../formal/SignalInfo/Sharp/Variance.lean) completes the square without dividing by a possibly zero variance. Lean checks the finite case needed here, including the endpoint $a=1$. The [two final bounds](../formal/SignalInfo/Sharp/VarianceBounds.lean) have the same types as their graph counterparts. The verifier checks that neither proof uses the graph optimum, the weighted Gibbs bound or the exponential estimate.

**Separation proof of Theorem 8.** The [Gibbs maximum](../formal/SignalInfo/Sharp/SupportPlanes.lean) gives one real density matrix for each linear test, initially with a free diagonal. The [joint region](../formal/SignalInfo/Sharp/SeparationData.lean) of diagonals, scores and entropies is closed and convex when scores and entropies may be decreased. [Strict separation](../formal/SignalInfo/Sharp/Separation.lean) yields one matrix at the required diagonal meeting both bounds. A uniform entropy bound allows the separating functional to have zero entropy coefficient. The witness can depend on the weights.

The verifier distinguishes two [final statements](../formal/SignalInfo/Sharp/SeparationGMT.lean). It checks that `weightedViaGMT` uses the graph-to-entropy implications of Appendix A without invoking the mixed optimum. The unconditional `weightedViaSeparation` has the same type as `weightedVariational`. It supplies the local graph trace proof, which uses the mixed optimum.

Both applications check support in a reference eigenbasis and allow singular states. The signal proofs extend from positive to nonnegative priors by continuity. The general observation that relative entropy is infinite outside the reference support and the historical conclusions in the [priority review](../SHARP-PRIORITY.md) are outside the Lean claims.

## Appendix A in Lean

[Proposition 3](../release/signal-information.pdf#page=22) quantifies over all finite sizes. The [entry point](../formal/SignalInfo/GMT/Equivalence.lean) proves `SignalRead.GMT.finiteGraphDuality : FiniteGMT ↔ OptimumFormula`. For each prior and threshold matrix, `OptimumFormula` says that the maximum real Gram entropy is the least upper bound of feasible Holevo values across all finite output dimensions. The lemma `attainmentIffFormula` derives a pure attaining ensemble from this statement using the real Gram realization.

The standalone verifier checks all six implications through the following proof dependencies.

| Implication | Formal argument |
| --- | --- |
| (i) → (ii) | [Graph weights](../formal/SignalInfo/GMT/Weights.lean) give the generator with a positive null vector. [Perron’s argument](../formal/SignalInfo/GMT/Perron.lean) and a [vanishing positive perturbation](../formal/SignalInfo/GMT/Graph.lean) cover disconnected graphs. |
| (ii) → (i) | [Spectral logarithms](../formal/SignalInfo/GMT/Logarithm.lean) identify the normalized site terms. [Moving the scalar shift](../formal/SignalInfo/GMT/Normalize.lean) and diagonal Golden–Thompson restore arbitrary potentials. |
| (ii) → (iii) | [Completing the polar unitary](../formal/SignalInfo/GMT/Unitary.lean) gives admissible edge transports. [Regularization](../formal/SignalInfo/GMT/Forward.lean) controls the entropy error for singular states. |
| (iii) → (ii) | [Gibbs equality](../formal/SignalInfo/GMT/Gibbs.lean), the [block fidelity identity](../formal/SignalInfo/GMT/Blocks.lean) and the [ensemble construction](../formal/SignalInfo/GMT/Representation.lean) give the [reverse trace comparison](../formal/SignalInfo/GMT/Reverse.lean). |
| (iii) → (iv) | [Real optimization and compactness](../formal/SignalInfo/GMT/Optimum.lean) include thresholds equal to one. The compactness argument relaxes the thresholds on the fixed alphabet. |
| (iv) → (iii) | [Use the actual fidelities](../formal/SignalInfo/GMT/Optimum.lean) as thresholds and apply the pure-state certificate to a realizing family. |

In [equation (23)](../release/signal-information.pdf#page=23), use a positive semidefinite $X$ of trace one with $\operatorname{Tr}X_{ii}>0$ for each label. [`representFactor`](../formal/SignalInfo/GMT/Representation.lean) works for any finite rectangular factor $X=A^*A$. It identifies the normalized block and output states, their mixture $AA^*$, the entropy difference and every block norm. [`crossNormAny`](../formal/SignalInfo/GMT/Blocks.lean) embeds both spaces into their direct sum, so no dimension comparison or invertibility is needed. The construction `represent` chooses a factor. Conversely, `canonicalFactor` builds the block density from the unrotated square roots of the signals. The reverse implication bounds the unitary pairing by the exact block norm. The dependency checker traces these steps to the final equivalence.

The [singular example](../formal/Audit.lean) takes $A=(1,1,1,1)/2$ with two labels and two coordinates per label. Lean proves that $X$ and its diagonal blocks fail positive definiteness, each diagonal trace is $1/2$, and the two identities still hold.

The [definitions](../formal/SignalInfo/GMT/Statements.lean) use real parts of complex traces and sum both orientations of every edge. Missing edges contribute zero. The verifier checks that the six implications occur in the proof of the equivalence and that its dependencies exclude `SignalRead.optimum`, `SignalRead.closed_bound` and `SignalRead.Ensemble.mixed_bound`. The separate corollary `finiteTraceBound` invokes the optimum to recover the finite case of the trace theorem. The infinite-graph theorem remains outside the scope of the finite equivalence.

## Theorem 7 in Lean

The 109 modules in [SignalInfo/Extension](../formal/SignalInfo/Extension/) contain 427 named theorems, including the [graph and dimension results](#graph-families-and-dimension). The declarations below are in `SignalRead.Extension`.

### Part (a) for density operators

[`logOptimum`](../formal/SignalInfo/Extension/LogOptimum.lean) and `logReplacement` use the operator formulas for both quantities. A [`State`](../formal/SignalInfo/Extension/States.lean) is a bounded positive operator on a complete complex inner product space with a chosen orthonormal basis indexed by the natural numbers. Its diagonal sums to one. Lean deduces square summability of its square root. The finite-dimensional statements are proved separately below. There are finitely many labels and every prior is strictly positive. The optimum allows symmetric thresholds up to and including one.

- **Root fidelity.** The [polar contraction](../formal/SignalInfo/Extension/OperatorPolar.lean) satisfies $CA=|A|$ for $A=\sqrt X\sqrt Y$. [Trace cyclicity](../formal/SignalInfo/Extension/Trace.lean) for products of Hilbert–Schmidt operators gives convergence of the trace series. [`traceKernel`](../formal/SignalInfo/Extension/TraceNorm.lean) produces a positive joint kernel with overlap exactly $\operatorname{Tr}|A|$. This is the direction needed for the upper bound. The proof constructs attaining [rank-one operators](../formal/SignalInfo/Extension/PureOperator.lean) directly. It needs no general theorem about maximizing over all purifications.
- **Relative entropy.** For $X=\rho_i$ and $Y=\sum_j p_j\rho_j$, [`sectionSup`](../formal/SignalInfo/Extension/Lindblad.lean) proves that leading corners converge to the supremum over **all** finite orthonormal families. The proof uses [lower semicontinuity](../formal/SignalInfo/Extension/Lower.lean) and [compression by a contraction](../formal/SignalInfo/Extension/Contraction.lean). [`logTraceLimit`](../formal/SignalInfo/Extension/LogTrace.lean) identifies that same finite value with
  $$\lim_{r\downarrow0}\operatorname{Tr}\!\left[(\log(X+rI)-\log(Y+rI))X\right].$$
  The code subtracts the same scalar $\log r$ from each logarithm. [`regTraceSeries`](../formal/SignalInfo/Extension/BasisTransfer.lean) verifies the trace series. For fixed $r>0$, [operator-norm convergence](../formal/SignalInfo/Extension/NormLimit.lean) and [continuous functional calculus](../formal/SignalInfo/Extension/CfcLift.lean) control the finite sections. Shifting both matrices adds two trace corrections that [vanish](../formal/SignalInfo/Extension/LogTail.lean) as $r$ decreases to zero. [Finite spectral bounds](../formal/SignalInfo/Extension/ShiftBound.lean) and [monotonicity in dimension](../formal/SignalInfo/Extension/ShiftCut.lean) justify the limit without assuming finite individual entropies.
- **Basis independence.** [`traceRoot_rebase`](../formal/SignalInfo/Extension/BasisTransfer.lean) and [`logChi_rebase`](../formal/SignalInfo/Extension/LogOptimum.lean) prove that changing the basis preserves fidelity and Holevo information. The relative entropy result is for signal–average pairs, where $Y\ge p_i X$. No assertion about arbitrary pairs with infinite relative entropy is needed.

For comparison, see [Hou and Qi, Theorem 2.4](https://arxiv.org/pdf/1107.0354#page=4) on purification overlaps and [Shirokov, §4.1, Proposition 4](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=10107&wshow=paper) on Lindblad approximation.

#### Matrix and compression lemmas for (a)

[`separableOptimum`](../formal/SignalInfo/Extension/Extension.lean) proves an attained maximum over finite families of countably indexed density matrices. Its hypotheses are finitely many labels, positive normalized priors and symmetric off-diagonal bounds at most one. A zero floor models a missing edge. The theorem includes a real pure optimizer in dimension $n$, its zero extension to countably many coordinates, and attainment in every finite dimension at least $n$. [`separableReplacement`](../formal/SignalInfo/Extension/Extension.lean) constructs one real pure ensemble whose fidelities dominate every admissible pairwise overlap and whose information is at least the input information.

- A [`Density`](../formal/SignalInfo/Extension/Countable.lean) has complex entries indexed by natural numbers, positive semidefinite leading corners and a diagonal summing to one. There is no rank restriction or individual entropy assumption.
- [`Joint`](../formal/SignalInfo/Extension/Purification.lean) tests positivity of all finite sections of the block matrix with diagonal blocks $X,Y$ and off-diagonal blocks $W,W^*$. [`overlapFeasible`](../formal/SignalInfo/Extension/Overlap.lean) asks for such a witness for each constrained pair, with $\sum_k \operatorname{Re} W_{kk}$ at least the floor. Each pair may use different purifications. Lean bounds the partial sums by the finite fidelities after adjoining a flag for lost mass. [Compactness](../formal/SignalInfo/Extension/Upper.lean) with decreasing slack covers unit thresholds. [Pure witnesses](../formal/SignalInfo/Extension/PureLift.lean) prove attainment.
- For a corner $X$ and its ensemble mean $Y$, the [relative entropy](../formal/SignalInfo/Extension/Relative.lean) uses $\mathrm{Tr}(X\log X-X\log Y-X+Y)$. The kernel inclusion proved there justifies ignoring the null space of $Y$. The [quadratic comparison](../formal/SignalInfo/Extension/Score.lean), [spectral formula](../formal/SignalInfo/Extension/Spectral.lean) and [compression inequality](../formal/SignalInfo/Extension/Compression.lean) yield monotonicity. [`tendstoRelative`](../formal/SignalInfo/Extension/Convergence.lean) proves convergence to a finite supremum for each label. `holevo` is their prior-weighted sum. [`flaggedLimit`](../formal/SignalInfo/Extension/Limit.lean) proves that the flagged Holevo values converge to this sum. The information in the flag is bounded by $\sum_i p_i r_i(-\log p_i)$, where $r_i$ is the discarded mass of label $i$.

### Part (b) in finite dimensions

[`deficiency`](../formal/SignalInfo/Extension/Deficiency.lean) proves the identity for every feasible ensemble and every choice of polar contractions satisfying the trace pairing, under the paper’s positive priors and strictly subunit thresholds. The three nonnegative contributions are the weighted fidelity slack, $D(\Gamma\Vert\Omega)$ and $-\log Z$.

1. [`polarEdges`](../formal/SignalInfo/Extension/Slack.lean) constructs contractions, with adjoints in the reverse direction. `priceGap` pairs the two orientations into one term for $i<j$ with coefficient $2(K_*)_{ij}\sqrt{p_i p_j}$. The code extends floors by zero. A positive multiplier forces a nonzero Gram entry by [`activeComponent`](../formal/SignalInfo/Extension/Components.lean) and hence a positive floor by complementary slackness.
2. [`includeQ`](../formal/SignalInfo/Extension/Remainder.lean) retains exactly the nonzero eigenvalues in each signal’s eigenbasis. [`supportPartition`](../formal/SignalInfo/Extension/SupportGap.lean) proves $Z\le 1$ by extending the support Gibbs state by zero and applying the measured Gibbs bound. Singular signals and unequal ranks are allowed.
3. [`omegaFormula` and `gibbsRemainder`](../formal/SignalInfo/Extension/Remainder.lean) identify the normalized exponential $\Omega=e^{T+B}/Z$ and compute the relative entropy of the Gram state with respect to it, $D(\Gamma\Vert\Omega)$. `supportGap` transfers the trace and entropy terms back to the ensemble.

### Part (c) in finite dimensions

[`rigidity`](../formal/SignalInfo/Extension/Rigidity.lean) fixes a maximizing real Gram matrix $G$ and assumes strictly subunit off-diagonal thresholds. It supplies a single family of optimal real vectors for all feasible ensembles. Equality holds precisely when one isometry $V$ sends every state to $|\psi_i\rangle\langle\psi_i|\otimes\mathrm{diag}(q_i)$, where the probability vector $q_i$ is constant on each connected component of the positive off-diagonal entries of $\log G$. Using diagonal auxiliary states amounts to choosing an eigenbasis for each component. Lean proves orthogonality between components and the necessary bound $n\leq\dim\mathcal H$.

1. [Equality in the measured Gibbs bound](../formal/SignalInfo/Extension/GibbsEquality.lean) determines the [Gram blocks](../formal/SignalInfo/Extension/Optimality.lean), including zero eigenvalues of the reference states.
2. [Equality along positive walks](../formal/SignalInfo/Extension/WalkEquality.lean) determines the [transport on supported columns](../formal/SignalInfo/Extension/Transport.lean). [Choosing a frame in each component](../formal/SignalInfo/Extension/Gauge.lean) gives a [common set of copy weights](../formal/SignalInfo/Extension/Copies.lean).
3. The [converse](../formal/SignalInfo/Extension/Classification.lean) computes the [entropy of these copies](../formal/SignalInfo/Extension/Amplify.lean). [Equal Gram matrices](../formal/SignalInfo/Extension/Isometry.lean) give the single isometry. The [component and rank lemmas](../formal/SignalInfo/Extension/Components.lean) identify the graph and prove the dimension bound.

### Golden–Thompson proof of parts (b) and (c)

The archive contains a second proof of both parts, following [the argument on page 14](../release/signal-information.pdf#page=14). The inequality and its equality criterion are classical. The proof below needs no Golden–Thompson axiom.

1. For finite complex Hermitian matrices, [`goldenTraceIff`](../formal/SignalInfo/Extension/GoldenEquality.lean) proves $\operatorname{Tr}e^{T+B}=\operatorname{Tr}(e^Te^B)$ if and only if $TB=BT$. The [dyadic trace inequality](../formal/SignalInfo/Extension/GoldenPowers.lean) and [Lie product formula](../formal/SignalInfo/Extension/GoldenProduct.lean) give [`goldenGap`](../formal/SignalInfo/Extension/GoldenTrace.lean). The first dyadic difference is half the squared Hilbert–Schmidt norm of $[e^{T/2},e^{B/2}]$. Vanishing of that norm forces commutation, which passes to the Hermitian logarithms.
2. [`goldenBound`](../formal/SignalInfo/Extension/GoldenSignal.lean) applies the trace inequality on the direct sum of the supports. [Zeroing the off-support rows and columns](../formal/SignalInfo/Extension/GoldenMask.lean) preserves the compressed Hamiltonian and the polar pairing. [Compression](../formal/SignalInfo/Extension/GoldenCompression.lean) identifies the product trace with the weighted sum of the diagonal blocks. No logarithm of a null eigenvalue enters the support Hamiltonian.
3. [`goldenDeficiency`](../formal/SignalInfo/Extension/GoldenDeficiency.lean) proves the same three-term identity as [`deficiency`](../formal/SignalInfo/Extension/Deficiency.lean), with a bound on the commutator for every permissible polar choice.
   $$\tfrac12\lVert[e^{T/2},e^{B/2}]\rVert_{\rm HS}^2\le 1-Z\le-\log Z\le S(G_*)-\chi.$$
   [`goldenShortfall`](../formal/SignalInfo/Extension/GoldenOptimal.lean) also works with any admissible symmetric multiplier normalized by $\operatorname{Tr}(e^K)=1$, with the dual certificate in place of the optimum. At equality, [`goldenOptimal`](../formal/SignalInfo/Extension/GoldenOptimal.lean) uses [Gibbs equality on the support](../formal/SignalInfo/Extension/GoldenContact.lean) and [trace equality](../formal/SignalInfo/Extension/GoldenChain.lean) to obtain $Z=1$, $\Gamma=e^{T+B}$ and $[T,B]=0$. Thus [active edges intertwine the local densities](../formal/SignalInfo/Extension/GoldenEdges.lean). The [rank identity](../formal/SignalInfo/Extension/GoldenRank.lean) is $\operatorname{rank}\bar\rho=\sum_i\operatorname{rank}\rho_i\ge n$.
4. [Positive walks](../formal/SignalInfo/Extension/GoldenWalk.lean) begin with contractions. [Every closed walk fixes the starting support](../formal/SignalInfo/Extension/GoldenReturn.lean), so the [two return products](../formal/SignalInfo/Extension/GoldenTransport.lean) give inverse maps there. At equality, for any permitted polar choice, [`goldenActive`](../formal/SignalInfo/Extension/GoldenAlignment.lean) identifies both return products of the projected edge with the respective support projections. [Root transports](../formal/SignalInfo/Extension/GoldenGauge.lean) agree on the supports regardless of the paths chosen. [Removing the diagonal shift](../formal/SignalInfo/Extension/GoldenAlignment.lean) gives the [joint Gram factorization](../formal/SignalInfo/Extension/GoldenNecessary.lean).
5. [`goldenRigidity`](../formal/SignalInfo/Extension/GoldenRigidity.lean) has the same statement as [`rigidity`](../formal/SignalInfo/Extension/Rigidity.lean). They share the Gram isometry construction and the entropy calculation that proves the converse. The verifier asks Lean to check that the two classification statements agree definitionally, including their hypotheses. It traces the dependencies of the Golden–Thompson bound, deficiency and classification and rejects a call to the earlier measured bound or its equality proof.

#### How the dyadic step works

[`dyadicBounds`](../formal/SignalInfo/Extension/GoldenPowers.lean) proves two estimates together for $m=2^k$. Write $t(A)=\operatorname{Re}\operatorname{Tr}A$. For any complex matrix $C$ and Hermitian matrices $X,Y$ of the same size, the estimates are

$$t(C^{2m})\le t((C^*C)^m),\qquad t((XY)^m)\le t(X^mY^m).$$

At $m=1$ the first difference is $\tfrac12\lVert C-C^*\rVert_{\rm HS}^2$ and the second vanishes. For the first estimate at $2m$, apply the first estimate at $m$ to $C^2$. Cyclicity gives the upper bound $t(((CC^*)(C^*C))^m)$. The second estimate at $m$ bounds this by $t(PQ)$ for $P=(CC^*)^m$ and $Q=(C^*C)^m$. Now $2t(PQ)\le t(P^2)+t(Q^2)=2t(Q^2)$ by positivity of $(P-Q)^2$ and cyclicity. For the second estimate at $2m$, apply the first at $m$ to $XY$, rotate the trace, then apply the second at $m$ to $X^2,Y^2$.

With $C=e^{T/2}e^{B/2}$, the first difference at $m=1$ is exactly the commutator term on page 14. [`splitDecreases` and `splitLimit`](../formal/SignalInfo/Extension/GoldenTrace.lean) show that the total trace gap dominates this first difference. The proof of [`commuteFromExp`](../formal/SignalInfo/Extension/GoldenEquality.lean) uses injectivity of the real exponential on the spectrum of a Hermitian matrix. It allows repeated eigenvalues.

## Graph families and dimension

The same standalone command checks each of the following results.

| Paper | Lean proof and scope |
| --- | --- |
| [Corollary 1](../release/signal-information.pdf#page=15) | [`planMax`](../formal/SignalInfo/Extension/ExactValue.lean) reduces arbitrary output dimensions to $n$ and proves attainment. [`exactPairs` and `allPairs`](../formal/SignalInfo/Extension/Prescribed.lean) give the two criteria under feasibility, positive priors and thresholds below one. |
| Proposition 2(c) | [`pathOptimum`](../formal/SignalInfo/Extension/PathOpt.lean) proves that every adjacent multiplier is positive for positive edge thresholds below one. [`sparseLogUnique`](../formal/SignalInfo/Extension/Contact.lean) gives uniqueness of the real symmetric positive definite completion with a tridiagonal logarithm. Priors may vary. |
| [Section 8](../release/signal-information.pdf#page=19) | [`rankIff` and `rankMaximum`](../formal/SignalInfo/Extension/RankPlan.lean) identify the feasible complex Gram matrices and prove attainment for a feasible rank cap. [`rankGap`](../formal/SignalInfo/Extension/RankGap.lean) proves the two exact maxima at rank two and their strict separation. The general dimension obstruction follows from [`rigidity`](../formal/SignalInfo/Extension/Rigidity.lean). |
| [Example 1](../release/signal-information.pdf#page=13) | [`pathForced` and `pathThree`](../formal/SignalInfo/Extension/PathThree.lean) give the binding edge magnitudes, spectrum and entropy at zero end overlap, and strict improvement when it is free. [`pathPrescribed` and `cyclePrescribed`](../formal/SignalInfo/Extension/PrescribedExamples.lean) show that fixing just the edges preserves the maximum and fixing all pairs strictly lowers it. |
| Proposition 2(a) | [`completeOptimal`, `completeSpectrum` and `completeGrowth`](../formal/SignalInfo/Extension/CompleteOpt.lean) prove the optimizer, the multiplicities via sums against arbitrary functions, and a uniform bound of three nats on the absolute asymptotic remainder. |
| Proposition 2(b) | [`TransitiveGraph`](../formal/SignalInfo/Extension/Symmetry.lean) uses vertex and unordered-edge permutations. [`derivative` and `increasing`](../formal/SignalInfo/Extension/Response.lean) identify the normalized edge value with the scaled logarithmic derivative and prove strict monotonicity. [`parameter` and `transitiveOptimum`](../formal/SignalInfo/Extension/Transitive.lean) prove existence, uniqueness and the optimal value. Connectivity is unnecessary. |
| Four-cycle specialization | [`fourHeat`](../formal/SignalInfo/Extension/Four.lean) diagonalizes the adjacency exponential. [`cycleThermal` and `cycleOptimal`](../formal/SignalInfo/Extension/CycleOptimal.lean) prove the partition function and optimum for $0<c<1$. The signed counterexample and the all-pairs comparison use $0<c<1/2$. |
| Appendix A, final remark | [`sharpDual`](../formal/SignalInfo/Extension/Symmetry.lean) realizes the bound for each admissible matrix when the prior can vary. |

## Three-state classification and exact examples

[`threeClass`](../formal/SignalInfo/Extension/ThreeClass.lean) starts with three linearly independent unit vectors, positive normalized priors and a nonzero weighted triple product. D1 and D2 use weak inequalities for every overlap magnitude and a strict entropy change. Competitors may use any finite dimension.

1. [`independentPD` and `gramStrict`](../formal/SignalInfo/Extension/Independent.lean) derive positive definiteness and distinct rays. [`signChanges`](../formal/SignalInfo/Extension/Signed.lean) constructs unit phases in the two real cases. [`rotateFacts`](../formal/SignalInfo/Extension/Rephase.lean) proves invariance of entropy and overlap magnitudes.
2. [`tripleDet`](../formal/SignalInfo/Extension/Triple.lean) isolates the real part of the triple product. [`varyTriple`](../formal/SignalInfo/Extension/Variation.lean) preserves magnitudes and positive definiteness. [`detOrder`](../formal/SignalInfo/Extension/DetOrder.lean) compares entropies by differentiating the difference of shifted sums of $x\log x$. [`phaseChange`](../formal/SignalInfo/Extension/Phases.lean) proves the existence cases of Jozsa and Schlienz directly.
3. In the positive gauge, [`strict_gain_iff`](../formal/SignalInfo/Mixed/Gain.lean) reduces D1 to a negative off-diagonal logarithm entry. In the negative gauge, the same module's `no_drop` excludes D2.

[`tableSpectra`, `tableEntropy` and `cyclePurities`](../formal/SignalInfo/Extension/Examples.lean) check the four uniform triples' characteristic polynomials and purities, both signed three-state entropy formulas and all three cycle purities. [`capacities`](../formal/SignalInfo/Extension/Capacity.lean) transfers the two exact capacity results from the explicit representatives to any unit vectors with the stated overlaps, including priors on the boundary of the simplex.

## Authoring sources

The standalone check above is sufficient for readers. The [Sharp modules](../formal/SignalInfo/Sharp/) are authored directly in the standalone project. In this checkout, [export_companions.py](export_companions.py) copies the [mixed-state](../../../studies/frontiers/signal-information/), [Appendix A](../equivalence/) and [extension](../extension/) sources into the corresponding subdirectories of `formal/SignalInfo/`. It rewrites module paths, the block-domination namespace and the corrected four-state theorem name. Shared results use the standalone versions of Theorems 2 and 6. The [release check](check_release.py) compares each exported module with that transformation of the original source.

For an additional check of the original source layout, follow the [frontier setup](../../../studies/frontiers/README.md#how-to-reproduce-the-checks) and run from the repository root

```sh
python3 papers/signal-information/verification/check_equivalence.py --extension
```

The extended check compiles all 145 companion modules against the original five shared modules. It compares the qualified names, source lines, printed signature hashes and axiom sets of all 636 companion theorems against the standalone [inventory](../formal/inventory.tsv). The [extended run](logs/extension.txt) checked 150 modules, 733 theorems and 1,612 local constants. The ZIP also includes the root import and a standalone core with nine additional four-cycle results, the complex entropy series and the strict-slack witness. The 25 Sharp modules are checked only by the integrated verifier.

Omit `--extension` to select just Appendix A and its dependencies. The [Appendix A log](logs/equivalence.txt) records 36 modules, 265 theorems and 589 replayed constants.

## Numerical and exact-rational checks

[check_signal_information.py](check_signal_information.py) runs on the Python 3.10+ standard library alone (no NumPy/SciPy dependency):

```sh
python3 -W error verification/check_signal_information.py
```

The [recorded run](logs/check_signal_information.txt) used Python 3.12.16. The repeat run used Python 3.15.3 with warnings treated as errors. For the four uniform three-state examples the script constructs the weighted matrices over the rationals, compares the coefficients of each characteristic polynomial with the product over the claimed roots including multiplicities, and checks the purity from the entries. It also tests a complex off-diagonal phase, negative and empty threshold sets and a rank-two example.

The remaining checks use floating point. They cover the prior grid for both capacities, seven signed cycles, the path optimum, six complete graphs and 24 seeded mixed ensembles. The free path entry was $0.1039397786$ and the entropy was $0.7181075988$ nats. The largest absolute primal–dual gap was $6.64\times10^{-14}$ on Python 3.12.16 and $7.69\times10^{-14}$ on Python 3.15.3. The script checks tolerances, including $10^{-9}$ for the mixed cases. Its last printed digits can vary by interpreter. These finite examples do not prove the general inequalities.

The [sharp-curve check](../../../tools/check_consequences.py) uses NumPy. From this directory's parent, run `python3 -B -Werror ../../tools/check_consequences.py`. The [recorded run](logs/curves.txt) passed 560 random cases and 105 equality cases per curve at tolerance $10^{-10}$. It also reproduces the three-label comparison with Nasser and Renes. The weighted program is verified in Lean.

## Check the release distribution

```sh
python3 verification/check_release.py
```

The checker verifies the release hashes, complete archive file lists, regular-file metadata, byte-for-byte agreement with the sources, shared licence and citation files, Lean digest in the manuscript and draft metadata. It checks all 145 companion exports and requires every paper index entry to appear in the theorem inventory. It also checks that all 51 distinct public proof tags in the manuscript occur in the standalone index. It does not run the Lean verifier or typeset the manuscript.

To rebuild the three ZIPs from a checked-out source tree, run `python3 verification/build_archives.py /path/to/empty-directory`. It reads the proof manifest, fixes ZIP entry times and permissions, and writes no repository files when given an external directory. The compressed bytes can depend on the compressor version.

## Manuscript and arXiv sources

The [submission source package](../release/signal-information-arxiv.zip) has exactly two root files, `signal-information.tex` and `signal-figures.pdf`. arXiv [compiles from the submission root](https://info.arxiv.org/help/submit_tex.html). The bibliography is inline. The [editable archive](../release/signal-information-source.zip) also contains the TikZ source, BibTeX citation record and licence inside a named directory. The [draft metadata](../paper/arxiv-metadata.txt) stays out of both ZIPs. It uses a one-paragraph ASCII abstract with the manuscript macros expanded, within [arXiv's metadata limit](https://info.arxiv.org/help/prep.html).

Run the following from the Paper V directory with [TeX Live 2025](https://info.arxiv.org/help/faq/texlive.html).

```sh
work=$(mktemp -d)
unzip -q release/signal-information-arxiv.zip -d "$work"
cd "$work"
export SOURCE_DATE_EPOCH=1798822800 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error signal-information.tex || exit 1
done
```

Fresh extractions of both source archives produced the same 27-page [draft PDF](../release/signal-information.pdf) byte for byte with pdfTeX 1.40.28, TeX Live 2025 and the fixed timestamp above. All fonts were embedded. References settled by the third pass, with no missing files, unresolved citations or overfull boxes. The EPS converter warning with shell escape disabled is harmless because the figure is supplied in PDF form. Redrawing the TikZ source with Tectonic preserved the previous figure's pixels at 200 dpi and updated its title metadata.

These are local compatibility checks. An eventual arXiv preview must be checked separately. The [authorship record](../AUTHORSHIP.md) describes the AI contributions and pending human review. The named author must decide whether to accept responsibility for the contents under [arXiv's policy](https://info.arxiv.org/help/moderation/index.html).
