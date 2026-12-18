# The Quantum Clock Puzzle with Dobby

[Watch the film](quantum-clocks-with-dobby.mp4) · [English captions](quantum-clocks-with-dobby.srt) · [Cover](quantum-clocks-with-dobby.jpg) · [Working draft](../../papers/cycle-obstruction/paper/cycle-obstruction.pdf)

**Why would a better network force a choice?** With three labs in a row, all three pairs can reach their best possible scores at once. Add the last link and every pair gets a better opportunity. The puzzle is whether the labs can take full advantage of all those opportunities together.

## Follow the triangle

The expanded explanation runs from **2:29 to 5:23**. A star represents the best average score for one pair if all the quantum pieces could be measured together. Each pair has its own star. The challenge is to reach those scores when each lab handles only its own pieces and the labs can exchange ordinary messages.

| Time | Watch for |
| --- | --- |
| 2:29 | The bottom pair, A and B, gain a direct link. They also keep their route through C. The extra information raises the star. |
| 2:53 | In the chain, a known half-turn shift can be undone. Turn the arrow back and it still has its original length. |
| 3:21 | With two routes, the same strategy can produce two signals that partly cancel. Watch the white wave shrink when a peak meets a valley. Turning the combined arrow afterward preserves its shorter length. |
| 3:54 | Try a different measurement. C mixes its two inputs, counts the photons and reports the result. When C detects one, A and B share a second photon between them. |
| 4:34 | The price becomes audible. Two pitches produce a beat. Remove one pitch and the beat disappears. Fixing the photon count removes the energy difference that carried C’s timing information in this strategy. |
| 4:58 | C is a bridge for A and B and a clock for its own comparisons. Can some other local measurement do both jobs perfectly? |

The examples explain why two particular approaches run into trouble. The stronger claim comes from the [draft’s argument in sections 8–10](../../papers/cycle-obstruction/paper/cycle-obstruction.tex). Under its assumptions, **if any pair reaches its star, every other pair on the triangle must fall short**, even with a separate correction for each pair on each recorded outcome. The full argument awaits human verification.

## Why the loop matters to the proof

Imagine drawing an arrow on each link pointing to the end holding its photon in one possible arrangement. These drawings represent parts of a quantum superposition. Measuring all the photon locations would disturb it.

In a chain, the number of photons at each lab fixes every arrow. Start at either end, where only one link comes in, and work inward. In a triangle, aim all the arrows clockwise. Each lab gets one photon. Reverse all three arrows and **each lab still gets one**. The same totals can now hide two physically distinct arrangements.

The proof turns that observation into a consistency check. Reaching a star leaves no room for a mismatch between certain contributions to the timing signal. With two stars, those matching requirements connect enough arrangements around the loop that the allowed measurements would have to treat the two opposite patterns as identical in the proof’s comparison. The rules for a complete measurement require those patterns to stay distinct in that same comparison. Sections 9–10 show the conflicting requirements explicitly. The duplicate totals alone do not establish the result.

## What the arrows and stars measure

The score averages the cosine of the error. A correct guess earns 1, a quarter-turn miss earns 0 and a half-turn miss earns −1. Every outcome counts. Unknown phases are independent and uniform over a full turn. Each illustrated link starts with one photon equally shared across its two ends. The labs have no additional shared entanglement.

The waves at 3:21 picture the two contributions to one timing estimate. In the simple relay example of section 5, they have lengths 1/2 and 1/4 before accounting for how often the outcome occurs. A half-turn changes their sum from 3/4 to 1/4. Those lengths illustrate the cancellation. To compute the score, the calculation also includes the probability of each outcome.

| Quantity | Score |
| --- | ---: |
| Neighboring labs in the chain | 0.500000 |
| Two ends of the chain | 0.250000 |
| A chosen pair with help from the third lab on the triangle | 0.603553 |
| Mean of three scores achieved by one triangle strategy with separate corrections | 0.559017 |
| Proposed analytic upper bound on that mean | 0.591956 |

The exact best three-pair average remains open. The third link can improve all three scores while putting simultaneous perfection out of reach. The crosses in the film indicate a missed target. They assign no particular score.

## Beyond the triangle

At **5:23**, the film extends the question to rings without shortcuts. The draft assumes pure links with full support and equal positive width around the ring. Under those assumptions, giving every link more identical copies can shrink the shortfall exponentially, while a positive gap remains for every finite number of copies.

At **5:41**, magnetic fields change the speed of the hands. At **5:58**, extra glass delays a light wave. Both are ways to encode another quantity in a phase difference. Section 8 applies when the quantum links, phase assumptions, measurement rules and score match the model. The illustrations describe potential applications of the mathematics. They do not report new experiments.

For more background, see [two-state quantum clocks](https://doi.org/10.1088/2058-9565/ad9e2e), [field comparisons with two separated ions](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.7.031050) and [phase delay in glass](https://www.cis.rit.edu/class/simg455/455-Notes-20073d.pdf#page=173).

## Credits

Research by [Jason Adams, @ealdent](https://github.com/ealdent), with substantial assistance from ChatGPT. See [authorship and verification status](../../papers/cycle-obstruction/AUTHORSHIP.md). Animation and script by Codex. ElevenLabs supplied George’s narration, the music and Dobby’s bark. Additional sound effects and the beat demonstration were synthesized in code.
