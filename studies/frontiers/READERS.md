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
