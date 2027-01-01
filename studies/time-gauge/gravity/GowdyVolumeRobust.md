# Can an energy correction make the two clock measurements agree?

**No, for the two specified rotor quantizations under the same launch identification.** For any fixed field grid, sufficiently close to unit area, a single binary measurement can separate their predictions with arbitrarily small error as the spatial lattice grows. This works separately for every pair of admissible scalar subtractions, even when chosen afresh for each lattice. It works on the positive momentum half-line alone.

The [moving coordinate](GowdyVolumeMoving.md) is $q-b$ where $b$ is log area. At launch $b=0$ we identify the two sets of field labels and the log-volume momentum $k$. We quantize separately, in one case before the coordinate change, in the other after it. This experiment tests those two regularizations and that identification. It does not exclude a different quantization, state correspondence or operator-valued correction.

## What the observer measures

Write $A$ for the original model and $B$ for the moving model on the same cyclic-invariant radiation space. For log volume $c$ ask whether log area at the crossing is at most $t$. By the [crossing construction](GowdyVolumeCrossing.lean), this is a test of log volume $G>c$ on the $b=t$ slice. Let $P_A(c,t)$ and $P_B(c,t)$ be the two crossing projections including the respective scalar corrections. Their distance is exactly the supremum over common unit inputs of the absolute difference in yes probabilities. [Translating the threshold](GowdyVolumeGapCov.lean) preserves the distance.

Assume $m\ge3$, $\eta>0$, $\hbar>0$. The first field step $\delta$ may be any real number. For **every** such grid there exists $r>0$ so that for every $0<|t|\le r$ and $\epsilon>0$ there is an integer $R$ with the following property.

* For every $N>R$ sites, every pair of [admissible scalar cuts](GowdyVolumeCost.md) and every $c$, there exists a normalized product probe $f\otimes v$ with $k\in[N-R,N+R]$ almost surely.
* Either the pinned preparation gives $\Pr_A-\Pr_B>1-\epsilon$ or the flat preparation gives $\Pr_B-\Pr_A>1-\epsilon$. In either case both probabilities use **the identical input**. This forces the larger probability above $1-\epsilon$ and the smaller below $\epsilon$.
* The bandwidth can be fixed before choosing $N$, the cuts or $c$. The scalar packet and which of the two preparations to use can depend on those choices. No single input is claimed to distinguish every possible pair of cuts.

See [positive_band](GowdyVolumeRobustPositive.lean) and [Witness.positive](GowdyVolumeRobustBand.lean). The latter places the product in the positive sector and proves unit norm. The test uses the probabilities of the full projections on that sector, without requiring that the projections preserve it. For each fixed such $t$ [fixed_grid](GowdyVolumeRobustGrid.lean) gives $\|P_A-P_B\|\to1$, the maximal possible distance.

## Why a scalar fails

For $X=A,B$ let $a_X(v,t)$ denote the integrated expectation of the bare $C_X/N^2$ along transport at $k=N$, starting in $v$. Define $\Delta(v,t)=a_A(v,t)-a_B(v,t)$. The drift $3t/4$ is identical. The [pinned](GowdyVolumeContrastBase.lean) vector has all field labels zero. The [flat](GowdyVolumeContrastUniform.lean) vector is the normalized constant superposition. These correspond to tent parameters $(2,2)$ and $(0,0)$ **in the preparation only**. The actual steps in both operators are $(\delta,\eta)$.

Both differences and their first derivatives vanish at launch. The second derivative equals $\hbar^2/\eta^2$ for the pinned vector and is nonpositive for the flat one. Controlling the remainder uniformly in $N$ gives
$$
 \Delta(v_{\rm pinned},t)-\Delta(v_{\rm flat},t)
 \ \ge\ \frac{\hbar^2}{4\eta^2}t^2 .
$$
[The proof](GowdyVolumeContrast.lean) uses a single time interval for all site counts. The integrated difference of two scalar cuts can shift both numbers by the same amount. It cannot eliminate their separation.

Turning this expectation argument into a probability test requires care. Bare actions are bounded uniformly on this time interval. Integrated cuts need not even be bounded after scaling. The proof [extracts converging bare actions](GowdyVolumeRobustBase.lean) on any putative sequence with poor discrimination. A **common** momentum phase cancels one correction exactly. [Monotonicity](GowdyVolumePhaseContrast.lean) bounds the other probability in the required direction, including for an unbounded residual phase. [Phase tracking](GowdyVolumeRunTrack.lean) and a separating scalar envelope then contradict a uniform probability bound in at least one direction. [Band truncation](GowdyVolumeBandTest.lean) approximates the scalar part uniformly over carriers, reciprocal phases and unit radiation vectors. A common modulation transports the witness to any threshold.

For an explicit uncut comparison when $\delta,\eta\ge2$, the [limiting action difference](GowdyVolumeKickTestGap.lean) for the usual tent divided by $t^2$ tends to $\hbar^2/(2\eta^2)$ from both sides of zero. For fixed sufficiently small nonzero $t$ and fixed $c$, [one envelope](GowdyVolumeKickTestScalar.lean) independent of $N$ then gives limiting probabilities one and zero.

## What survives changing all cutoffs?

For **any** sequence of the allowed field grids, [refining_band](GowdyVolumeRobustOrientation.lean) constructs $t_i>0$ tending to zero and widths $R_i$ such that whenever $N>(i+1)R_i$, relative width is below $1/(i+1)$ and the probability gap exceeds $1-1/(i+1)$. This holds before taking a limit. [refining](GowdyVolumeRobustRefine.lean) also states the projection norm limit directly with diverging site thresholds.

This is a failure of uniform agreement near launch. The test uses momentum of order $N$, and the time window may shrink as field steps shrink. It leaves open agreement at fixed nonzero time under a simultaneous limit, convergence on any chosen fixed low-energy states and the physical choice of quantization.
