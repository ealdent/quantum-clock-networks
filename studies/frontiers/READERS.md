# Can both readers be consulting the same list?

One clock contains two qubits. Each is paired with a matching qubit in a material system. There is an energy penalty for any mismatch. The clock can be read in two ways. One setting, A, supplies a four-step cycle. Another, G, supplies two independent switches. The two possibilities use the same four-dimensional space of paired labels. [Compare the scores](../../explainer/index.html#case/clock-record-time/1).

## What is tested

A trusted reference is entangled with the material input. Keep it for the final test. In the paired material–reference basis, each label predicts a pure state. Test the prediction with its rank-one projector. The score is the mean pass probability, including all reports. It is **not** the probability that the guessed order of events is historically correct.

The working assumption for the alternative explanation is one list of positive, **subnormalized** four-by-four matrices $\tau_i$ with $\sum_i\tau_i=I/4$. Their traces include the probabilities of selecting the entries. The reader can use the setting and the hidden index to pick a reported label. It cannot replace the stored state by a new one. This is the [archive model](../../explainer/index.html#source/studies/frontiers/clock-record-time/Archive.lean). It permits arbitrary coherences. A [random choice of label](../../explainer/index.html#proof/ReaderArchive.deterministic) cannot do better than the best label on each entry, separately for each setting.

The finite proof also applies whenever a model gives a positive joint table of the two counterfactual reports. Even an underlying continuous list with measurable state and response functions reduces to such a table by integrating the state times the two conditional response probabilities. Its row and column sums reproduce the two ensembles. This last integration step is a mathematical observation outside the finite Lean model.

## Why the two scores compete

Use the sign of the second qubit in its X basis to split the four-dimensional space into two two-dimensional blocks. Both readers test X on the first qubit in the positive block. In the negative block A tests Y and G tests X. [The basis change](../../explainer/index.html#proof/ReaderArchive.tables) recovers the phases in [the original table](../../explainer/index.html#note/clock-record-time/Time.md). The term X or Y means a test in one of two perpendicular qubit bases.

Write a hidden state's negative block as $\left(\begin{smallmatrix}p&\bar z\\z&q\end{smallmatrix}\right)$, of mass $m=p+q$. Positivity gives $|z|^2\le pq$. Thus

$$
 (2\mathrm{Re}\,z)^2+(2\mathrm{Im}\,z)^2
 \le 4pq\le m^2.
$$

This argument includes zero mass, and the off-block entries never enter the pass probability. The two absolute biases add as vectors. Their summed length is at most the total negative-block mass $1/2$. Each reader can get at most $1/2$ from the positive block. In the other block each gets at most half its mass plus half its own bias. Consequently the unrestricted finite scores obey

$$
 \max(4F_A-3,0)^2+\max(4F_G-3,0)^2\le 1.
$$

[Principal minor](../../explainer/index.html#proof/ReaderArchive.disk) · [Born probabilities](../../explainer/index.html#proof/ReaderArchive.reward_identity) · [Randomized labels](../../explainer/index.html#proof/ReaderArchive.random_frontier) · [Bound in the original coordinates](../../explainer/index.html#proof/ReaderArchive.tested_frontier).

## Six entries attain the boundary

Choose $x,y\ge0$ with $x^2+y^2\le1$. Use the two X eigenstates in the common block at weight $1/4$ each. Use four qubit states in the other block at weight $1/8$ each. Their Bloch vectors are $(\pm y,\pm x,0)$, taking the signs independently. Report the corresponding sign in each basis. These matrices sum to $I/4$. The scores are $(3+x)/4$ and $(3+y)/4$.

The [explicit matrices](../../explainer/index.html#proof/ReaderArchive.six_archive) and [exact scores](../../explainer/index.html#proof/ReaderArchive.tested_attainment) give every point on the upper arc. The [feasibility theorem](../../explainer/index.html#proof/ReaderArchive.achievable) concerns exceeding two requested thresholds. It does not assert that every point below the arc is a pair of exact scores. Six entries suffice. Minimality is not claimed.

| Requirement | Best allowed by a common list |
|---|---|
| Both scores equal | $(6+\sqrt2)/8$, about 92.68% each |
| Cycle score exactly one | Switch score at most 75% |
| Switch score exactly one | Cycle score at most 75% |

## The stationary quantum alternative

In the same coordinates prepare $\Omega=\tfrac12\sum_i |i\rangle_C|i\rangle_{SR}$, where the last ket is the paired material and reference label. [Normalization](../../explainer/index.html#proof/ReaderArchive.unit_omega) and [stationarity](../../explainer/index.html#proof/ReaderArchive.stationary) hold for any diagonal penalty that vanishes on the paired coordinates. Measuring the transpose of a target projector on the clock prepares that target with weight $1/4$ on the other side. [Contraction](../../explainer/index.html#proof/ReaderArchive.prepare) and [both perfect measurements](../../explainer/index.html#proof/ReaderArchive.perfect_reading) establish unit scores with the same average state.

The result excludes a preassigned list with relabelling alone. It leaves a stationary quantum source that permits different measurements. This is related to [channel steering](https://arxiv.org/abs/1411.0397) and to [Busch and Heinosaari’s perpendicular qubit tests](https://arxiv.org/pdf/0706.1415#page=9). The new formal work applies those ideas to these two calibrated readers and supplies exact witnesses on both sides of the comparison. It does not establish first priority for the qubit tradeoff.

Whether a readout **preserves** the original allowed sector is a separate physical question. The derivation above imposes stationarity on the prepared state. It does not impose energy conservation on every operation or identify a physical trigger for reading. [Inspect the sector test](../../explainer/index.html#case/clock-record-time/2).

## What remains after a reading?

There are two questions about the same output preparation. On one copy, does the joint probe and reference pass the test for the reported transformation? On a separate copy, do the clock and probe still match in the original copying basis? Write $F$ and $s$ for the two probabilities. Both count every run. Keeping a readable copy of the label on the original clock is an additional condition.

**For the four labels, a perfect reading forces exactly 75% of the pairings to fail.** Requiring every pairing to survive forces $F\le 1/4$. At the equal-score ceiling of a common list, the minimum failure rate is $48.77863989\ldots\%$. If the mean beats that ceiling, at least one reader exceeds that failure rate. [Try the two tests](../../explainer/index.html#case/clock-record-time/2) · [Certified interval](../../explainer/index.html#proof/PairedTest.loss_range) · [Strict implication](../../explainer/index.html#proof/PairedTest.above_mean).

### Upper bound including repairs

In dimension $d$ let the calibrated phases $w_{ji}$ have modulus one. Given a report $j$ the target on the probe and reference is $d^{-1/2}\sum_i w_{ji}|i,i\rangle$. Keep a branch for each report, final clock coordinate $c$ and any purification or work indices. The output amplitudes $x_e(i,r)$ can be arbitrary except for total squared norm one. The copies used for the two tests have the same preparation. This already allows wrong reference labels, arbitrary correlations between the two systems and any final repairs.

Split the branch into matching coordinates $i=c$ and the rest. The target has squared mass $p=1/d$ on the first part. If the two parts of the branch have squared masses $s_e,t_e$, its contribution to $F$ is at most $(\sqrt{p s_e}+\sqrt{(1-p)t_e})^2$ by Cauchy–Schwarz. Sum the branches using $\sum_e\sqrt{s_e t_e}\le\sqrt{s(1-s)}$. Therefore

$$
 F \le B_p(s),\qquad B_p(s)=(\sqrt{ps}+\sqrt{(1-p)(1-s)})^2.
$$

For a requested score $F_0\ge p$, necessarily $s\le B_p(F_0)$. To see which side of the curve to use, write $\sqrt p=\cos\theta$, $\sqrt s=\cos\alpha$, $\sqrt{F_0}=\cos\beta$ in the first quadrant. Then $|\theta-\alpha|\le\beta\le\theta$, so $\alpha\ge\theta-\beta$. For a lower request the best survival is simply one. The proof in Lean works directly with square roots.

[Branch bound](../../explainer/index.html#proof/SectorTest.tradeoff) · [Target mass](../../explainer/index.html#proof/PairedTest.balanced) · [Inversion](../../explainer/index.html#proof/SectorTest.inverse) · [General finite outputs](../../explainer/index.html#proof/PairedTest.survival_le) · [Perfect reading](../../explainer/index.html#proof/PairedTest.perfect).

### A measurement that attains the limit

Assume $d>1$ and the phase columns are orthogonal. Choose $a=\sqrt s$ and $b=\sqrt{(1-s)/(d-1)}$. Act only on the clock with one Kraus matrix per outcome,

$$
 K_j(c,i)=\frac{\bar w_{jc} w_{ji}}{\sqrt d}
 \begin{cases}a&c=i,\\ b&c\ne i.\end{cases}
$$

In $\sum_j K_j^\dagger K_j$ the off-diagonal entries vanish by phase orthogonality. Each diagonal gives $a^2+(d-1)b^2=1$. The clock retains the original label with probability $a^2$ for every copied input. Contracting the entangled calibration input against each target and summing gives $(a+(d-1)b)^2/d=B_p(s)$. Take $s=B_p(F_0)$ to attain the optimum.

[Completeness](../../explainer/index.html#proof/PairedTest.instrument) · [All copied inputs](../../explainer/index.html#proof/PairedTest.input_independent) · [Exact score](../../explainer/index.html#proof/PairedTest.achieves) · [Optimal measurement](../../explainer/index.html#proof/PairedTest.optimum) · [Both tables](../../explainer/index.html#proof/PairedTest.each_setting) · [Unchanged average](../../explainer/index.html#proof/PairedTest.marginal).

The original paired space is a specified test on particular factors. Its failure probability measures disturbance of that pairing. The construction makes no energy-conserving implementation claim. An apparatus that replaces the average state loses the premise for the common-list ceiling, even though the separate disturbance inequality still holds. The broader [argument for arbitrary subspaces](../../explainer/index.html#note/clock-record-time/Sector.md) uses projection geometry. The full finite calculation here concerns the pair constraint.
