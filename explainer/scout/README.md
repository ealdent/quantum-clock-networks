# The Quantum Clock Puzzle with Scout

[Watch the 4-minute film](quantum-clocks-with-scout.mp4) · [Captions](quantum-clocks-with-scout.srt) · [Cover](quantum-clocks-with-scout.jpg) · [Research draft](../../papers/cycle-obstruction/paper/cycle-obstruction.pdf)

Scout watches two tennis balls go round a circle. The yellow one is a quarter of a lap ahead. Draw a line from the middle to each ball and you’ve got two clock hands. Now hide the hands. How could you tell how far apart they are?

## Follow the pictures

| Time | Look for |
| --- | --- |
| 0:00 | The same gap appears first as part of a lap, then as part of a turn. |
| 0:21 | An atom supplies a rhythm. The hand shows where you are in that rhythm, called the phase. |
| 0:56 | Two labs share one photon. Each local reading looks random. The gap between readings gives them a clue. |
| 1:17 | The white arrow marks their guess. The yellow ball shows the answer so we can score it. Every try counts. |
| 1:32 | A star marks how well a pair could do if all the quantum pieces could be measured together. Can messages alone bridge the distance? |
| 1:49 | Three labs form a chain. The middle lab helps the two ends compare clocks. All three pairs can reach their own stars in one strategy. |
| 2:11 | Another link closes the triangle. Each star moves up because the extra photon gives the joint measurement more information. |
| 2:22 | The top lab can give up its own clock to help the bottom pair. The surprising claim is that **every** allowed strategy falls short for a second pair if the first reaches its star. |
| 2:40 | The labs can do well for everyone. Giving each link more copies can bring all the scores closer to their targets. |
| 2:57 | Two hands turn at different speeds in different magnetic fields. |
| 3:14 | A wave travels through extra glass. Watch how far its peaks move. |
| 3:30 | Choose one comparison to favor, or aim for good answers all around. Scout has a third idea. |

## What the stars measure

The score averages the cosine of the error over many rounds. A perfect guess gets 1 point, a quarter-turn miss gets 0, and a half-turn miss gets −1. The star is the highest **average** for that pair when a single measurement can use the entire network. A star can be below 1 because even that measurement has limited information.

In the drawing, each link supplies one photon spread equally across two ends. The separated labs can work on their own pieces and exchange ordinary messages. They have no extra shared entanglement. A single strategy can use a different correction for every pair and outcome. The crosses in the triangle mean a target was missed. They do not specify the other pairs’ scores.

| In this example | Score |
| --- | ---: |
| Neighbors in the chain | 0.500000 |
| Two ends of the chain | 0.250000 |
| Any chosen triangle pair with help from the third lab | 0.603553 |
| Mean across all three pairs in one achievable triangle strategy | 0.559017 |
| Analytic upper bound on that mean in the draft | 0.591956 |

The extra link can improve **all three** scores. The question is whether two pairs can both reach their higher targets. The exact best three-pair average remains open.

The [manuscript](../../papers/cycle-obstruction/paper/cycle-obstruction.tex) covers trees in sections 1–2 and the triangle in sections 5–6 and 11. Sections 7–10 explain why a gap can shrink exponentially with more copies and still be positive for every finite number on a ring with no shortcuts. The two-pair result assumes pure links of fixed total number, full support and equal positive width on the ring. The film illustrates these claims with drawings of guesses and scores. The drawings are not experimental data.

## How a clock turns into a sensor

In a [two-state quantum clock](https://doi.org/10.1088/2058-9565/ad9e2e), the two parts of the state accumulate phase at different rates. The changing gap supplies the clock hand. A change in the hand’s position can also reveal something about its surroundings.

* **Magnets.** Prepare two atoms the same way and wait equally long. If one hand turns faster in a stronger field, the gap can tell you how the fields differ. Researchers have [measured field differences with two separated ions](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.7.031050).
* **Glass.** Use the same material and wavelength in two equal paths. Replacing more air with glass in one path [delays the wave](https://www.cis.rit.edu/class/simg455/455-Notes-20073d.pdf#page=173). The gap between peaks gives a thickness clue. A single phase reading cannot count whole extra turns.

The network result carries over when the effect to be measured produces the same local phase shifts on the same quantum links. Section 8 also assumes independent phases uniform over one turn, the same measurement restrictions and the same pairwise score. A different sensor setup can have different limits.

## Credits

Research by [Jason Adams, @ealdent](https://github.com/ealdent), with substantial assistance from ChatGPT. The [working draft](../../papers/cycle-obstruction/README.md) awaits full human verification. See [authorship and review status](../../papers/cycle-obstruction/AUTHORSHIP.md).

Animation and script by Codex. ElevenLabs generated the narration in George’s voice, the instrumental score and Scout’s bark. Chalk sounds, clock ticks, chimes and pops were made in code.
