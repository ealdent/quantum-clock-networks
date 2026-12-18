# The Quantum Clock Puzzle

**Start with Dobby** · [Watch the revised film](dobby/quantum-clocks-with-dobby.mp4) · [English captions](dobby/quantum-clocks-with-dobby.srt) · [How the triangle works](dobby/README.md)

At 2:29, follow the two routes between the bottom labs. You can see why a correction that worked in the chain can come too late in the triangle, and what the helper gives up to get one pair to its star.

The [earlier four-minute cut](scout/quantum-clocks-with-scout.mp4) and [its guide](scout/README.md) are still available. The original cut below spends more time on the mathematics.

## Original cut

[Watch the film](the-quantum-clock-puzzle.mp4) · [English captions](the-quantum-clock-puzzle.srt) · [Cover image](the-quantum-clock-puzzle.jpg) · [Research draft](../papers/cycle-obstruction/paper/cycle-obstruction.pdf)

Three labs share two quantum links. Add a third link and any one pair can do better with help from the remaining lab. Can two pairs reach their new targets together?

The film follows [Jason Adams’ working draft](../papers/cycle-obstruction/README.md). The full argument awaits human verification. See the [authorship and review notes](../papers/cycle-obstruction/AUTHORSHIP.md) for the contributions of ChatGPT and the scope of the checks.

## Where to jump in

| Time | What to watch for |
| --- | --- |
| 0:14 | Two arrows turning at different speeds make one quantum clock hand. |
| 0:49 | Two labs share a single photon. The timing information lives in their relationship. |
| 1:26 | A quarter-turn error earns zero points. The score averages points across all attempts. |
| 1:47 | A chain has one path between each pair. All three comparisons can reach their targets together. |
| 2:06 | A third link raises the targets. In the draft’s model, even two pairs on this triangle cannot both reach them. |
| 2:28 | Reverse all three arrows. Each lab still gets one photon. |
| 2:55 | The zero-length path illustrates the conflict at the heart of the proof. |
| 3:27 | The best three-pair average is still unknown. |
| 3:45 | More copies can shrink the gap exponentially. |
| 3:56 | Glass, magnets and starlight give three ways to think about phase. |

## What the numbers mean

The benchmark is the best average cosine of the phase error when one lab can measure all the quantum systems together. The separate labs can exchange ordinary messages, have no additional shared entanglement and must count every attempt. In the balanced triangle, each link supplies one photon in an equal superposition across its two ends. The two-pair limit allows separate calibration for each pair and measurement outcome.

| Triangle score | Value | Where it comes from |
| --- | ---: | --- |
| One chosen pair with help from the third lab | 0.603553 | Attainable, sections 5–6. The helper may give up its own clock. |
| Three-pair average from one explicit strategy | 0.559017 | Attainable with separate calibration, sections 5 and 11. |
| Proposed analytic ceiling on the three-pair average | 0.591956 | Upper bound, section 11. The best attainable value remains open. |

The film rounds these values to three decimals. The exponential curve illustrates the trend in section 7. Its points are schematic. The two arrow patterns represent terms in a superposition. Measuring each photon’s location would change the state.

## Beyond clocks

A [two-state quantum clock](https://doi.org/10.1088/2058-9565/ad9e2e) uses a phase that changes with time. Other physical quantities can also change phase.

* **Glass** changes the [optical phase of transmitted light](https://www.cis.rit.edu/class/simg455/455-Notes-20073d.pdf#page=173). With the same glass and wavelength, an extra thickness produces an extra shift.
* **Magnetic fields** can make two atomic phases advance at different rates. Researchers have [measured field differences using two separated ions](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.7.031050).
* **Telescopes** can [combine starlight to distinguish fine details](https://www.eso.org/public/teles-instr/technology/interferometry/). This is an analogy. An observatory can physically combine beams, which changes the allowed measurements.

The glass and magnet examples illustrate how to pose the same mathematical problem. Section 8 applies when local phase shifts act on the same link states, the unknown phases are independent and uniform over a turn, and the measurement rules and pairwise scoring stay the same. The film makes no claim of a new experiment or a universal limit on sensor accuracy.

The illustrations, score and sound effects were generated in code. The synthetic narration uses [Kokoro](https://huggingface.co/hexgrad/Kokoro-82M).
