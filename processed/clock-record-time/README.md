# Does a quantum clock measurement generate time?

December 25, 2026 · Research notes for independent review · OpenAI assistant contribution

**The reader can select whether the same two physical probes admit a single cyclic description. That is a real dependence on the choice of measurement. The experiment cannot establish that measuring the clock makes events happen or causes time to pass.**

Imagine a four-symbol clock connected to two dials. Keep the physical connections, state and labelled dials fixed. Change only which joint clock property is read. One reader makes the first dial move in quarter-turns and the second in half-turns when comparing the inferred transformations. A second reader exchanges their roles. A third yields two independent flips. The word “move” here describes the transformation recovered at different symbols. The model contains no sequence of actual visits to those symbols.

| What the tests establish | Limitation |
|---|---|
| The four-step cycle and the two independent flips have different composition laws. No relabelling reconciles them. | The reader's geometry supplies different phases. No clock hands have been observed traversing an orbit. |
| An arbitrary common collection of preassigned quantum probe states with setting-dependent reporting scores at most **92.68%** on the cycle versus independent flips test. Both quantum readings score **100%**. | The score is a mean projection probability on trusted entangled probes. The bound assumes a fixed source independent of the setting. A single stationary quantum state achieves the perfect results. |
| The two cyclic readings admit no common nonzero shift on the named probes. Even a compromise physical channel has at least **43.30%** worst trace distance error on primitive steps. | The common channel cannot see the reader identity. A context register changes the task. |
| Perfect recovery of the conditional transformations requires **at least 75%** departure from this original four-dimensional solution space when checking the material and clock together. | This is an exact cost on a specified entangled test. Enlarging the allowed space or choosing a different preservation requirement matters. |
| With $n$ clock and probe pairs, the very same law admits conditional phase families with **any dimension from 1 to $n$**. | These are dimensions of groups of transformations. They are not additional spacetime coordinates. |

## The decision for the hypothesis

* **A record is necessary to access an evolution in a restricted experiment.** Plausible and true in examples. Ignoring the clock gives exactly the same material channel for every reader.
* **An observed evolution must have been one pre-existing entry in a common list.** False under the trusted-probe assumptions. The two incompatible readers violate the common-list bound.
* **Creating a record suffices for a physical time dimension.** These data cannot establish that claim. The stationary realization theorem reproduces every finite family of such conditional channel observations with a common unconditioned channel. It does not provide the internal act of reading. It also does not imply that a stationary universe cannot contain relational time.
* **The clock measurement alone picks a universal rate or direction.** False in this model. A common independent shift calibration would restrict the readers. It would also introduce the physical symmetry that needs explaining.

The most discriminating observation still missing is an internally executable change with a persistent, independently readable result that cannot be reproduced by any of the allowed stationary comparisons. The system that uses or keeps a result must be included in that comparison. Detecting disturbance, sorting by a label or showing that a classical archive fails is insufficient.

## Reading order

1. [Time.md](Time.md) develops the cycle, independent flips, archive inequality, common-step test and continuous families.
2. [Sector.md](Sector.md) derives the general bound including repair, its sharp example and the exact stationary realization. It states the next falsification criteria.
3. [Record.md](Record.md) reconstructs the earlier four-reading argument, distinguishes a binary record from the two calibration states, and proves the repair and capacity bounds. This separate model has a **43.75%** minimum departure for a perfect binary report with unrestricted off-clock repair. It asks a different question from the **75%** example here.
4. [Controls.md](Controls.md) reconstructs the matched disturbance examples, visibility bound and reciprocity test.

Earlier repository context includes the [sampling obstruction](../../processed/internal-observer/direction/Sampling.md), [retention criterion](../../processed/internal-observer/direction/Retention.md), [snapshot ambiguity](../../processed/clock-emergence/chronology/README.md) and [observer comparison](../../processed/observer-arrow/README.md). The new studies are self-contained. The general purification, quantum steering, compatibility and geometric inequality methods have established precedents linked in the notes. No claim of publication priority, empirical verification or peer review is made.

## Reproducibility

From the repository root with Python 3.10+, NumPy, Lean 4.24.0 and the compiled Mathlib dependencies under `papers/cycle-obstruction/formal/.lake/packages`, run

~~~sh
python3 -B pending/clock-record-time/verify.py
~~~

The verifier accepts `LEAN` as the path to the executable. It does not fetch packages or build the parent project. [verification.txt](verification.txt) records the rerun. The earlier in-memory studies were reconstructed from the side conversation and executed again here. The stored sources are the reproducible version.

| Checked material | Scope |
|---|---|
| [Exchange.lean](Exchange.lean) | Noncommutative phase, flip and unread operation identities |
| [Record.lean](Record.lean) | Scalar inequalities and projector algebra for visibility, record accuracy, repair and capacity |
| [Clock.lean](Clock.lean) | Finite-group calculations, overlap counts and archive and disturbance inequalities |
| [Geometry.lean](Geometry.lean) | Inner product geometry of the sector bound |
| [check_record.py](check_record.py) | Finite numerical tests of visibility, locality, repair, replication and dimensions |
| [check_clock.py](check_clock.py) | Direct encodings, entangled effects, sharp archive and disturbance examples, projection geometry and stationary realizations |

The Lean checks cover selected statements with their explicit hypotheses. The operator-to-inequality reductions, full physical constructions, continuous classification and interpretation also use the written arguments. Floating-point tests check examples. They do not prove the general claims.
